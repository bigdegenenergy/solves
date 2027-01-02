import OMAStatements.S_mo_349265_c3

/-!
Proof of OMA.S_mo_349265_c3.main (MathOverflow 349265, both questions).

Core lemmas bound, earlier, neighbor, sq, leg, mulT, pos, scaled, entries,
stays, and the 3x3 product grid construction are adapted from mo-349265-c2.
-/

open OMA.S_mo_349265_c3

namespace OMA.P_mo_349265_c3

/-! ### Section 1: Core lemmas (adapted from mo-349265-c2) -/

private lemma bound {t : T} {x : ℕ} (h : Valid t) (hx : Has t x) :
    t ≤ (x ^ 2, x ^ 2, x ^ 2) := by
  obtain ⟨a, b, c⟩ := t
  change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at h
  obtain ⟨ha, hb, e⟩ := h
  have bc : b < c := by nlinarith
  have ca : c ≤ a ^ 2 := by nlinarith [Nat.pow_le_pow_left (show b + 1 ≤ c by omega) 2]
  change a ≤ x ^ 2 ∧ b ≤ x ^ 2 ∧ c ≤ x ^ 2
  change x = a ∨ x = b ∨ x = c at hx
  rcases hx with rfl | rfl | rfl <;> constructor <;> try constructor
  all_goals nlinarith

private lemma earlier {s : T} {m n : ℕ} (h : m ≤ n) (hs : s ∈ round n) :
    s ∈ round m := by
  induction h with
  | refl => exact hs
  | step _ ih => exact ih hs.1

private lemma neighbor {t : T} (ht : Stable t) {x : ℕ} (hx : Has t x) :
    ∃ s, Stable s ∧ s ≠ t ∧ Has s x := by
  classical
  by_contra bad
  let A : Set T := {s | Valid s ∧ s ≠ t ∧ Has s x}
  have fin : A.Finite := (Set.finite_Iic (x ^ 2, x ^ 2, x ^ 2)).subset
    (fun _ hs => bound hs.1 hs.2.2)
  have out (s : T) (hs : s ∈ A) : ∃ n, s ∉ round n := by
    by_contra! hn
    exact bad ⟨s, hn, hs.2⟩
  choose f hf using out
  let := fin.fintype
  obtain ⟨N, hN⟩ := (Set.finite_univ.image (fun s : A => f s.val s.property)).bddAbove
  obtain ⟨s, hs, ne, mem⟩ := (ht (N + 1)).2 x hx
  have sa : s ∈ A := ⟨earlier (Nat.zero_le _) hs, ne, mem⟩
  exact hf s sa (earlier (hN (Set.mem_image_of_mem _ (show (⟨s, sa⟩ : A) ∈ Set.univ from trivial))) hs)

private lemma sq (a : ℕ) :
    (a ^ 2 % 16 = 0 ∧ 4 ∣ a) ∨ a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 4 ∨ a ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 16)
  generalize he : a % 16 = r at *
  interval_cases r <;> norm_num <;> omega

private lemma leg {t : T} (h : Valid t) : ∃ y, Has t y ∧ 4 ∣ y := by
  obtain ⟨a, b, c⟩ := t
  have e : a ^ 2 + b ^ 2 = c ^ 2 := h.2.2
  by_cases ha : 4 ∣ a
  · exact ⟨a, Or.inl rfl, ha⟩
  by_cases hb : 4 ∣ b
  · exact ⟨b, Or.inr (Or.inl rfl), hb⟩
  have sa := sq a
  have sb := sq b
  have sc := sq c
  omega

private def mulT (t : T) (i : ℕ) : T := (i * t.1, i * t.2.1, i * t.2.2)

private lemma pos {t : T} (ht : Valid t) {i : ℕ} (hi : Has t i) : 0 < i := by
  obtain ⟨a, b, c⟩ := t
  simp only [Valid, Has] at ht hi
  rcases hi with rfl | rfl | rfl <;> nlinarith [ht.1, ht.2.1, ht.2.2]

private lemma scaled {t : T} (ht : Valid t) {i : ℕ} (hi : 0 < i) :
    Valid (mulT t i) := by
  refine ⟨Nat.mul_pos hi ht.1, Nat.mul_le_mul_left i ht.2.1, ?_⟩
  simp only [mulT, mul_pow, ← mul_add, ht.2.2]

private lemma entries (t : T) (i x : ℕ) :
    Has (mulT t i) x ↔ ∃ j, Has t j ∧ x = i * j := by
  simp [Has, mulT, or_and_right, exists_or]

private lemma stays {F : Set T} (h : Supported F) : ∀ t ∈ F, Stable t := by
  intro t ht n
  induction n generalizing t with
  | zero => exact (h t ht).1
  | succ n ih =>
    refine ⟨ih t ht, fun x hx => ?_⟩
    obtain ⟨s, hs, ne, mem⟩ := (h t ht).2 x hx
    exact ⟨s, ih s hs, ne, mem⟩

/-! ### Section 2: Stability helper lemmas -/

private lemma two_mul_sq_ne_sq {a c : ℕ} (ha : 0 < a) : 2 * a ^ 2 ≠ c ^ 2 := by
  induction a using Nat.strongRecOn generalizing c with
  | ind a ih =>
    intro h
    have hc2 : 2 ∣ c := by
      have : 2 ∣ c ^ 2 := ⟨a ^ 2, h.symm⟩
      exact Nat.prime_two.dvd_of_dvd_pow this
    obtain ⟨k, rfl⟩ := hc2
    have ha2 : 2 ∣ a := by
      have : 2 ∣ a ^ 2 := ⟨k ^ 2, by nlinarith⟩
      exact Nat.prime_two.dvd_of_dvd_pow this
    obtain ⟨j, rfl⟩ := ha2
    exact ih j (by omega) (by omega) (c := k) (by nlinarith)

private lemma lt_second {t : T} (h : Valid t) : t.1 < t.2.1 := by
  rcases eq_or_lt_of_le h.2.1 with heq | hlt
  · exfalso
    have : 2 * t.1 ^ 2 = t.2.2 ^ 2 := by
      have := h.2.2
      rw [← heq] at this
      linarith
    exact two_mul_sq_ne_sq h.1 this
  · exact hlt

private lemma other_stable_triple {x : ℕ} (hx : StableInt x) (t : T) :
    ∃ s, Stable s ∧ s ≠ t ∧ Has s x := by
  obtain ⟨t₁, ht₁, hx₁⟩ := hx
  by_cases h : t₁ = t
  · subst h
    exact neighbor ht₁ hx₁
  · exact ⟨t₁, ht₁, h, hx₁⟩

private lemma stable_of_supported_ext {F : Set T}
    (h : ∀ t ∈ F, Valid t ∧ ∀ x, Has t x →
      (∃ s ∈ F, s ≠ t ∧ Has s x) ∨ StableInt x) :
    ∀ t ∈ F, Stable t := by
  let G : Set T := F ∪ {s | Stable s}
  have hG : Supported G := by
    rintro t (ht | ht)
    · refine ⟨(h t ht).1, fun x hx => ?_⟩
      rcases (h t ht).2 x hx with ⟨s, hs, hne, hsx⟩ | hst
      · exact ⟨s, Or.inl hs, hne, hsx⟩
      · obtain ⟨s, hs, hne, hsx⟩ := other_stable_triple hst t
        exact ⟨s, Or.inr hs, hne, hsx⟩
    · refine ⟨ht 0, fun x hx => ?_⟩
      obtain ⟨s, hs, hne, hsx⟩ := neighbor ht hx
      exact ⟨s, Or.inr hs, hne, hsx⟩
  intro t ht
  exact stays hG t (Or.inl ht)

private lemma not_stableInt_of_at_most_one {x : ℕ}
    (h : ∀ t₁ t₂, Valid t₁ → Has t₁ x → Valid t₂ → Has t₂ x → t₁ = t₂) :
    ¬ StableInt x := by
  rintro ⟨t₁, ht₁, hx₁⟩
  obtain ⟨t₂, ht₂, hne, hx₂⟩ := neighbor ht₁ hx₁
  exact hne (h t₂ t₁ (ht₂ 0) hx₂ (ht₁ 0) hx₁)

private lemma stable_both_of_only_two {x : ℕ} {t₁ t₂ : T} (hne : t₁ ≠ t₂)
    (h : ∀ t, Valid t → Has t x → t = t₁ ∨ t = t₂) (hx : StableInt x) :
    Stable t₁ ∧ Stable t₂ := by
  obtain ⟨s₁, hs₁, hx₁⟩ := hx
  obtain ⟨s₂, hs₂, hne', hx₂⟩ := neighbor hs₁ hx₁
  rcases h s₁ (hs₁ 0) hx₁ with rfl | rfl <;>
    rcases h s₂ (hs₂ 0) hx₂ with rfl | rfl
  · exact absurd rfl hne'
  · exact ⟨hs₁, hs₂⟩
  · exact ⟨hs₂, hs₁⟩
  · exact absurd rfl hne'

/-! ### Section 3: Product grid and explicit 4-cycle -/

private def HasGridCycle (x : ℕ) : Prop :=
  ∃ F : Set T, F.Finite ∧ Supported F ∧ (∀ t ∈ F, Stable t) ∧
    ∃ (k : ℕ) (hk : 2 ≤ k) (ts : Fin k → T) (ys : Fin k → ℕ),
      Function.Injective ts ∧
      Function.Injective ys ∧
      (∀ i, ts i ∈ F) ∧
      (∀ i, Has (ts i) (ys i) ∧
        Has (ts ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) ∧
      Connected x (ys ⟨0, by omega⟩)

private lemma hasGridCycle_of_connected {x y : ℕ} (hxy : Connected x y)
    (hy : HasGridCycle y) : HasGridCycle x := by
  obtain ⟨F, hF, hS, hSt, k, hk, ts, ys, hts, hys, hmem, hadj, hconn⟩ := hy
  exact ⟨F, hF, hS, hSt, k, hk, ts, ys, hts, hys, hmem, hadj, hxy.trans hconn⟩

private lemma prod_grid_cycle {A B : T} (hA : Valid A) (hB : Valid B)
    (hnp : A.1 * B.2.1 ≠ A.2.1 * B.1) {i j : ℕ} (hi : Has A i) (hj : Has B j) :
    HasGridCycle (i * j) ∧ StableInt (i * j) := by
  let I (t : T) : Set ℕ := {x | Has t x}
  have fin (t : T) : (I t).Finite :=
    (Set.finite_singleton t.2.2 |>.insert t.2.1 |>.insert t.1)
  let F : Set T := (mulT B '' I A) ∪ (mulT A '' I B)
  have hFin : F.Finite := ((fin A).image _).union ((fin B).image _)
  have diff (u v : ℕ) (hu : u ∈ I A) : mulT B u ≠ mulT A v := by
    intro e
    have e₁ : u * B.1 = v * A.1 := congrArg Prod.fst e
    have e₂ : u * B.2.1 = v * A.2.1 := congrArg (fun t : T => t.2.1) e
    have hu0 : 0 < u := pos hA hu
    have hmul : u * (A.1 * B.2.1) = u * (A.2.1 * B.1) := by
      calc u * (A.1 * B.2.1) = A.1 * (u * B.2.1) := by ring
        _ = A.1 * (v * A.2.1) := by rw [e₂]
        _ = A.2.1 * (v * A.1) := by ring
        _ = A.2.1 * (u * B.1) := by rw [← e₁]
        _ = u * (A.2.1 * B.1) := by ring
    exact hnp (Nat.eq_of_mul_eq_mul_left hu0 hmul)
  have hSup : Supported F := by
    rintro t (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · refine ⟨scaled hB (pos hA hu), fun x hx => ?_⟩
      obtain ⟨v, hv, rfl⟩ := (entries B u x).mp hx
      exact ⟨mulT A v, Or.inr ⟨v, hv, rfl⟩, (diff u v hu).symm,
        (entries A v _).mpr ⟨u, hu, mul_comm _ _⟩⟩
    · refine ⟨scaled hA (pos hB hv), fun x hx => ?_⟩
      obtain ⟨u, hu, rfl⟩ := (entries A v x).mp hx
      exact ⟨mulT B u, Or.inl ⟨u, hu, rfl⟩, diff u v hu,
        (entries B u _).mpr ⟨v, hv, mul_comm _ _⟩⟩
  have hSt : ∀ t ∈ F, Stable t := stays hSup
  have hStableIJ : StableInt (i * j) :=
    ⟨mulT B i, hSt _ (Or.inl ⟨i, hi, rfl⟩), (entries B i _).mpr ⟨j, hj, rfl⟩⟩
  let ts : Fin 4 → T := fun idx =>
    match idx with
    | ⟨0, _⟩ => mulT A B.1
    | ⟨1, _⟩ => mulT B A.2.1
    | ⟨2, _⟩ => mulT A B.2.1
    | ⟨3, _⟩ => mulT B A.1
  let ys : Fin 4 → ℕ := fun idx =>
    match idx with
    | ⟨0, _⟩ => A.2.1 * B.1
    | ⟨1, _⟩ => A.2.1 * B.2.1
    | ⟨2, _⟩ => A.1 * B.2.1
    | ⟨3, _⟩ => A.1 * B.1
  have hA12 : A.1 < A.2.1 := lt_second hA
  have hB12 : B.1 < B.2.1 := lt_second hB
  have hA1pos : 0 < A.1 := hA.1
  have hB1pos : 0 < B.1 := hB.1
  have hts_inj : Function.Injective ts := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    · exact absurd hab.symm (diff A.2.1 B.1 (Or.inr (Or.inl rfl)))
    · exfalso
      have : B.1 * A.1 = B.2.1 * A.1 := congrArg Prod.fst hab
      nlinarith
    · exact absurd hab.symm (diff A.1 B.1 (Or.inl rfl))
    · exact absurd hab (diff A.2.1 B.1 (Or.inr (Or.inl rfl)))
    · exact absurd hab (diff A.2.1 B.2.1 (Or.inr (Or.inl rfl)))
    · exfalso
      have : A.2.1 * B.1 = A.1 * B.1 := congrArg Prod.fst hab
      nlinarith
    · exfalso
      have : B.2.1 * A.1 = B.1 * A.1 := congrArg Prod.fst hab
      nlinarith
    · exact absurd hab.symm (diff A.2.1 B.2.1 (Or.inr (Or.inl rfl)))
    · exact absurd hab.symm (diff A.1 B.2.1 (Or.inl rfl))
    · exact absurd hab (diff A.1 B.1 (Or.inl rfl))
    · exfalso
      have : A.1 * B.1 = A.2.1 * B.1 := congrArg Prod.fst hab
      nlinarith
    · exact absurd hab (diff A.1 B.2.1 (Or.inl rfl))
  have hys_inj : Function.Injective ys := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals dsimp [ys] at hab
    · nlinarith
    · exact absurd hab.symm hnp
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · exact absurd hab hnp
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hts_mem : ∀ idx : Fin 4, ts idx ∈ F := by
    intro idx
    fin_cases idx
    · exact Or.inr ⟨B.1, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨A.2.1, Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inr ⟨B.2.1, Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inl ⟨A.1, Or.inl rfl, rfl⟩
  have hadj : ∀ idx : Fin 4, Has (ts idx) (ys idx) ∧
      Has (ts ⟨(idx.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (ys idx) := by
    intro idx
    fin_cases idx <;> dsimp [ts, ys]
    · exact ⟨Or.inr (Or.inl (mul_comm _ _)), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl (mul_comm _ _))⟩
    · exact ⟨Or.inl (mul_comm _ _), Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, Or.inl (mul_comm _ _)⟩
  have hconn : Connected (i * j) (ys ⟨0, by omega⟩) := by
    have hstep1 : Connected (i * j) (i * B.1) :=
      Relation.ReflTransGen.single
        ⟨mulT B i, hSt _ (Or.inl ⟨i, hi, rfl⟩),
          (entries B i _).mpr ⟨j, hj, rfl⟩,
          (entries B i _).mpr ⟨B.1, Or.inl rfl, rfl⟩⟩
    have hstep2 : Connected (i * B.1) (A.2.1 * B.1) :=
      Relation.ReflTransGen.single
        ⟨mulT A B.1, hSt _ (Or.inr ⟨B.1, Or.inl rfl, rfl⟩),
          (entries A B.1 _).mpr ⟨i, hi, mul_comm _ _⟩,
          (entries A B.1 _).mpr ⟨A.2.1, Or.inr (Or.inl rfl), mul_comm _ _⟩⟩
    exact hstep1.trans hstep2
  exact ⟨⟨F, hFin, hSup, hSt, 4, by omega, ts, ys, hts_inj, hys_inj, hts_mem, hadj, hconn⟩,
    hStableIJ⟩

private lemma stable_mul_of_nonprop {A B : T} (hA : Valid A) (hB : Valid B)
    (hnp : A.1 * B.2.1 ≠ A.2.1 * B.1) {i j : ℕ} (hi : Has A i) (hj : Has B j) :
    StableInt (i * j) :=
  (prod_grid_cycle hA hB hnp hi hj).2

/-! ### Section 4: Standard triple families and multiples of 4 -/

private def tOdd (k : ℕ) : T :=
  (2 * k + 1, 2 * k * (k + 1), 2 * k * (k + 1) + 1)

private def tEven (k : ℕ) : T :=
  (2 * k, k ^ 2 - 1, k ^ 2 + 1)

private lemma valid_tOdd {k : ℕ} (hk : 1 ≤ k) : Valid (tOdd k) := by
  dsimp [Valid, tOdd]
  refine ⟨by omega, by nlinarith, ?_⟩
  ring

private lemma valid_tEven {k : ℕ} (hk : 3 ≤ k) : Valid (tEven k) := by
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have hk2' : 2 * k + 1 ≤ k ^ 2 := by nlinarith
  dsimp [Valid, tEven]
  refine ⟨by omega, by omega, ?_⟩
  zify [hk2]
  ring

private lemma nonprop_tOdd {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) (hne : j ≠ l) :
    (tOdd j).1 * (tOdd l).2.1 ≠ (tOdd j).2.1 * (tOdd l).1 := by
  dsimp [tOdd]
  intro heq
  have hZ : (2 * (j : ℤ) + 1) * (2 * l * (l + 1)) - 2 * j * (j + 1) * (2 * l + 1) = 0 := by
    have : (2 * (j : ℤ) + 1) * (2 * l * (l + 1)) = 2 * j * (j + 1) * (2 * l + 1) := by
      exact_mod_cast heq
    linarith
  have hfac : (2 * (j : ℤ) + 1) * (2 * l * (l + 1)) - 2 * j * (j + 1) * (2 * l + 1) =
      2 * ((l : ℤ) - j) * (2 * j * l + j + l + 1) := by ring
  rw [hfac] at hZ
  have hpos : (0 : ℤ) < 2 * (j : ℤ) * l + j + l + 1 := by
    have : (1 : ℤ) ≤ j := by exact_mod_cast hj
    have : (1 : ℤ) ≤ l := by exact_mod_cast hl
    nlinarith
  have hlj : (l : ℤ) - j = 0 := by nlinarith
  have : l = j := by omega
  exact hne this.symm

private lemma nonprop_tEven_odd_tOdd {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hne : m ≠ j) :
    (tEven (2 * m + 1)).1 * (tOdd j).2.1 ≠ (tEven (2 * m + 1)).2.1 * (tOdd j).1 := by
  have h1 : (tEven (2 * m + 1)).1 = 2 * (tOdd m).1 := rfl
  have h2 : (tEven (2 * m + 1)).2.1 = 2 * (tOdd m).2.1 := by
    dsimp [tEven, tOdd]
    have : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
    zify [this]
    ring
  rw [h1, h2]
  intro heq
  apply nonprop_tOdd hm hj hne
  linarith

private lemma valid_345 : Valid (3, 4, 5) := ⟨by decide, by decide, by decide⟩
private lemma valid_51213 : Valid (5, 12, 13) := ⟨by decide, by decide, by decide⟩
private lemma valid_81517 : Valid (8, 15, 17) := ⟨by decide, by decide, by decide⟩

private lemma grid_mul_four {w : ℕ} (hw : 5 ≤ w) :
    HasGridCycle (4 * w) ∧ StableInt (4 * w) := by
  by_cases hw5 : w = 5
  · subst hw5
    exact prod_grid_cycle valid_345 valid_51213 (by decide)
      (Or.inr (Or.inl rfl)) (Or.inl rfl)
  by_cases hw6 : w = 6
  · subst hw6
    have h := prod_grid_cycle valid_345 valid_81517 (by decide)
      (Or.inl rfl) (Or.inl rfl)
    simpa using h
  have hw7 : 7 ≤ w := by omega
  rcases Nat.even_or_odd w with ⟨r, hr⟩ | ⟨j, hj⟩
  · have hr4 : 4 ≤ r := by omega
    have hrw : w = 2 * r := by omega
    rw [hrw]
    have hnp : (3, 4, 5).1 * (tEven r).2.1 ≠ (3, 4, 5).2.1 * (tEven r).1 := by
      dsimp [tEven]
      have : 1 ≤ r ^ 2 := by nlinarith
      have : 3 * (r ^ 2 - 1) > 4 * (2 * r) := by
        zify [this]
        nlinarith
      omega
    exact prod_grid_cycle valid_345 (valid_tEven (by omega)) hnp
      (Or.inr (Or.inl rfl)) (Or.inl rfl)
  · have hj3 : 3 ≤ j := by omega
    rw [hj]
    have hnp : (3, 4, 5).1 * (tOdd j).2.1 ≠ (3, 4, 5).2.1 * (tOdd j).1 := by
      change (tOdd 1).1 * (tOdd j).2.1 ≠ (tOdd 1).2.1 * (tOdd j).1
      exact nonprop_tOdd (j := 1) (l := j) (by omega) (by omega) (by omega)
    exact prod_grid_cycle valid_345 (valid_tOdd (by omega)) hnp
      (Or.inr (Or.inl rfl)) (Or.inl rfl)

private lemma stable_mul_four {w : ℕ} (hw : 5 ≤ w) : StableInt (4 * w) :=
  (grid_mul_four hw).2

/-! ### Section 5: Odd and even chain lemmas -/

private def oddChainC (c : ℕ) : ℕ → ℕ
  | 0 => c
  | k + 1 => (oddChainC c k ^ 2 + 1) / 2

private def oddChainT (c : ℕ) (k : ℕ) : T :=
  (oddChainC c k, (oddChainC c k ^ 2 - 1) / 2, oddChainC c (k + 1))

private lemma oddChainC_prop {c : ℕ} (hOdd : Odd c) (h7 : 7 ≤ c) :
    ∀ k, Odd (oddChainC c k) ∧ 7 ≤ oddChainC c k := by
  intro k
  induction k with
  | zero => exact ⟨hOdd, h7⟩
  | succ k ih =>
    obtain ⟨⟨m, hm⟩, hge⟩ := ih
    have hm3 : 3 ≤ m := by omega
    have hval : oddChainC c (k + 1) = 2 * m * (m + 1) + 1 := by
      simp only [oddChainC, hm]
      have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m * (m + 1) + 1) := by ring
      omega
    rw [hval]
    exact ⟨⟨m * (m + 1), by ring⟩, by nlinarith⟩

private lemma oddChainC_lt {c : ℕ} (hOdd : Odd c) (h7 : 7 ≤ c) (k : ℕ) :
    oddChainC c k < oddChainC c (k + 1) := by
  obtain ⟨⟨m, hm⟩, hge⟩ := oddChainC_prop hOdd h7 k
  have hm3 : 3 ≤ m := by omega
  have hval : oddChainC c (k + 1) = 2 * m * (m + 1) + 1 := by
    simp only [oddChainC, hm]
    have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m * (m + 1) + 1) := by ring
    omega
  rw [hval, hm]
  nlinarith

private lemma oddChainT_valid {c : ℕ} (hOdd : Odd c) (h7 : 7 ≤ c) (k : ℕ) :
    Valid (oddChainT c k) := by
  obtain ⟨⟨m, hm⟩, hge⟩ := oddChainC_prop hOdd h7 k
  have hm3 : 3 ≤ m := by omega
  have hb : (oddChainC c k ^ 2 - 1) / 2 = 2 * m * (m + 1) := by
    rw [hm]
    have : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) := by
      have : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
      zify [this]; ring
    omega
  have hc : oddChainC c (k + 1) = 2 * m * (m + 1) + 1 := by
    simp only [oddChainC, hm]
    have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m * (m + 1) + 1) := by ring
    omega
  dsimp [oddChainT]
  rw [hb, hc, hm]
  exact valid_tOdd (by omega)

private lemma oddChainT_mid_stable {c : ℕ} (hOdd : Odd c) (h7 : 7 ≤ c) (k : ℕ) :
    StableInt ((oddChainC c k ^ 2 - 1) / 2) := by
  obtain ⟨⟨m, hm⟩, hge⟩ := oddChainC_prop hOdd h7 k
  have hm3 : 3 ≤ m := by omega
  have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
  obtain ⟨w, hw⟩ := h2
  have hb : (oddChainC c k ^ 2 - 1) / 2 = 4 * w := by
    rw [hm]
    have h1 : (2 * m + 1) ^ 2 - 1 = 2 * (4 * w) := by
      have : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
      zify [this]
      have hwz : (m : ℤ) * (m + 1) = 2 * w := by exact_mod_cast hw
      nlinarith
    omega
  rw [hb]
  apply stable_mul_four
  have : 12 ≤ m * (m + 1) := by nlinarith
  omega

private lemma oddChain_hyp {t₀ : T} (hV : Valid t₀) (hOdd : Odd t₀.2.2) (h7 : 7 ≤ t₀.2.2)
    (ha : StableInt t₀.1) (hb : StableInt t₀.2.1) : Stable t₀ := by
  set c := t₀.2.2
  let F : Set T := {t₀} ∪ Set.range (oddChainT c)
  have hF : ∀ t ∈ F, Valid t ∧ ∀ x, Has t x →
      (∃ s ∈ F, s ≠ t ∧ Has s x) ∨ StableInt x := by
    intro t ht
    rcases ht with ht | ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff] at ht
      subst t
      refine ⟨hV, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inr ha
      · exact Or.inr hb
      · left
        refine ⟨oddChainT c 0, Or.inr ⟨0, rfl⟩, ?_, Or.inl rfl⟩
        intro heq
        have h1 : oddChainC c 1 = c := congrArg (fun u : T => u.2.2) heq
        have hlt : c < oddChainC c 1 := oddChainC_lt hOdd h7 0
        omega
    · refine ⟨oddChainT_valid hOdd h7 k, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · left
        cases k with
        | zero =>
          refine ⟨t₀, Or.inl rfl, ?_, Or.inr (Or.inr rfl)⟩
          intro heq
          have h1 : c = oddChainC c 1 := congrArg (fun u : T => u.2.2) heq
          have hlt : c < oddChainC c 1 := oddChainC_lt hOdd h7 0
          omega
        | succ k =>
          refine ⟨oddChainT c k, Or.inr ⟨k, rfl⟩, ?_, Or.inr (Or.inr rfl)⟩
          intro heq
          have h1 : oddChainC c (k + 1) = oddChainC c (k + 2) :=
            congrArg (fun u : T => u.2.2) heq
          have hlt : oddChainC c (k + 1) < oddChainC c (k + 2) :=
            oddChainC_lt hOdd h7 (k + 1)
          omega
      · exact Or.inr (oddChainT_mid_stable hOdd h7 k)
      · left
        refine ⟨oddChainT c (k + 1), Or.inr ⟨k + 1, rfl⟩, ?_, Or.inl rfl⟩
        intro heq
        have h1 : oddChainC c (k + 2) = oddChainC c (k + 1) :=
          congrArg (fun u : T => u.2.2) heq
        have hlt : oddChainC c (k + 1) < oddChainC c (k + 2) :=
          oddChainC_lt hOdd h7 (k + 1)
        omega
  exact stable_of_supported_ext hF t₀ (Or.inl rfl)

private lemma oddChain_bridge {tₐ t_b : T} (hVa : Valid tₐ) (hVb : Valid t_b)
    (hne : tₐ ≠ t_b) (h1 : tₐ.1 = t_b.1) (hOdd : Odd t_b.2.2) (h7 : 7 ≤ t_b.2.2)
    (ha2 : StableInt tₐ.2.1) (ha3 : StableInt tₐ.2.2) (hb2 : StableInt t_b.2.1) :
    Stable tₐ ∧ Stable t_b := by
  set c := t_b.2.2
  let F : Set T := {tₐ, t_b} ∪ Set.range (oddChainT c)
  have hF : ∀ t ∈ F, Valid t ∧ ∀ x, Has t x →
      (∃ s ∈ F, s ≠ t ∧ Has s x) ∨ StableInt x := by
    intro t ht
    rcases ht with (ht | ht) | ⟨k, rfl⟩
    · subst ht
      refine ⟨hVa, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨t_b, Or.inl (Or.inr rfl), hne.symm, Or.inl h1⟩
      · exact Or.inr ha2
      · exact Or.inr ha3
    · rw [Set.mem_singleton_iff] at ht
      subst t
      refine ⟨hVb, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨tₐ, Or.inl (Or.inl rfl), hne, Or.inl h1.symm⟩
      · exact Or.inr hb2
      · left
        refine ⟨oddChainT c 0, Or.inr ⟨0, rfl⟩, ?_, Or.inl rfl⟩
        intro heq
        have h1' : oddChainC c 1 = c := congrArg (fun u : T => u.2.2) heq
        have hlt : c < oddChainC c 1 := oddChainC_lt hOdd h7 0
        omega
    · refine ⟨oddChainT_valid hOdd h7 k, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · left
        cases k with
        | zero =>
          refine ⟨t_b, Or.inl (Or.inr rfl), ?_, Or.inr (Or.inr rfl)⟩
          intro heq
          have h1' : c = oddChainC c 1 := congrArg (fun u : T => u.2.2) heq
          have hlt : c < oddChainC c 1 := oddChainC_lt hOdd h7 0
          omega
        | succ k =>
          refine ⟨oddChainT c k, Or.inr ⟨k, rfl⟩, ?_, Or.inr (Or.inr rfl)⟩
          intro heq
          have h1' : oddChainC c (k + 1) = oddChainC c (k + 2) :=
            congrArg (fun u : T => u.2.2) heq
          have hlt : oddChainC c (k + 1) < oddChainC c (k + 2) :=
            oddChainC_lt hOdd h7 (k + 1)
          omega
      · exact Or.inr (oddChainT_mid_stable hOdd h7 k)
      · left
        refine ⟨oddChainT c (k + 1), Or.inr ⟨k + 1, rfl⟩, ?_, Or.inl rfl⟩
        intro heq
        have h1' : oddChainC c (k + 2) = oddChainC c (k + 1) :=
          congrArg (fun u : T => u.2.2) heq
        have hlt : oddChainC c (k + 1) < oddChainC c (k + 2) :=
          oddChainC_lt hOdd h7 (k + 1)
        omega
  exact ⟨stable_of_supported_ext hF tₐ (Or.inl (Or.inl rfl)),
    stable_of_supported_ext hF t_b (Or.inl (Or.inr rfl))⟩

private def evenChainM (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => (evenChainM m k ^ 2 + 1) / 2

private def evenChainT (m : ℕ) (k : ℕ) : T :=
  (2 * evenChainM m k, evenChainM m k ^ 2 - 1, 2 * evenChainM m (k + 1))

private lemma evenChainM_prop {m : ℕ} (hOdd : Odd m) (h5 : 5 ≤ m) :
    ∀ k, Odd (evenChainM m k) ∧ 5 ≤ evenChainM m k := by
  intro k
  induction k with
  | zero => exact ⟨hOdd, h5⟩
  | succ k ih =>
    obtain ⟨⟨r, hr⟩, hge⟩ := ih
    have hr2 : 2 ≤ r := by omega
    have hval : evenChainM m (k + 1) = 2 * r * (r + 1) + 1 := by
      simp only [evenChainM, hr]
      have : (2 * r + 1) ^ 2 + 1 = 2 * (2 * r * (r + 1) + 1) := by ring
      omega
    rw [hval]
    exact ⟨⟨r * (r + 1), by ring⟩, by nlinarith⟩

private lemma evenChainM_lt {m : ℕ} (hOdd : Odd m) (h5 : 5 ≤ m) (k : ℕ) :
    evenChainM m k < evenChainM m (k + 1) := by
  obtain ⟨⟨r, hr⟩, hge⟩ := evenChainM_prop hOdd h5 k
  have hr2 : 2 ≤ r := by omega
  have hval : evenChainM m (k + 1) = 2 * r * (r + 1) + 1 := by
    simp only [evenChainM, hr]
    have : (2 * r + 1) ^ 2 + 1 = 2 * (2 * r * (r + 1) + 1) := by ring
    omega
  rw [hval, hr]
  nlinarith

private lemma evenChainT_valid {m : ℕ} (hOdd : Odd m) (h5 : 5 ≤ m) (k : ℕ) :
    Valid (evenChainT m k) := by
  obtain ⟨⟨r, hr⟩, hge⟩ := evenChainM_prop hOdd h5 k
  have hr2 : 2 ≤ r := by omega
  have hc : 2 * evenChainM m (k + 1) = evenChainM m k ^ 2 + 1 := by
    simp only [evenChainM, hr]
    have : (2 * r + 1) ^ 2 + 1 = 2 * (2 * r * (r + 1) + 1) := by ring
    omega
  dsimp [evenChainT]
  rw [hc]
  exact valid_tEven (by omega)

private lemma evenChainT_mid_stable {m : ℕ} (hOdd : Odd m) (h5 : 5 ≤ m) (k : ℕ) :
    StableInt (evenChainM m k ^ 2 - 1) := by
  obtain ⟨⟨r, hr⟩, hge⟩ := evenChainM_prop hOdd h5 k
  have hr2 : 2 ≤ r := by omega
  have hb : evenChainM m k ^ 2 - 1 = 4 * (r * (r + 1)) := by
    rw [hr]
    have : 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
    zify [this]; ring
  rw [hb]
  exact stable_mul_four (by nlinarith)

private lemma evenChain_hyp {t₀ : T} {m : ℕ} (hV : Valid t₀) (hc : t₀.2.2 = 2 * m)
    (hOdd : Odd m) (h5 : 5 ≤ m) (ha : StableInt t₀.1) (hb : StableInt t₀.2.1) :
    Stable t₀ := by
  let F : Set T := {t₀} ∪ Set.range (evenChainT m)
  have hF : ∀ t ∈ F, Valid t ∧ ∀ x, Has t x →
      (∃ s ∈ F, s ≠ t ∧ Has s x) ∨ StableInt x := by
    intro t ht
    rcases ht with ht | ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff] at ht
      subst t
      refine ⟨hV, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inr ha
      · exact Or.inr hb
      · left
        refine ⟨evenChainT m 0, Or.inr ⟨0, rfl⟩, ?_, Or.inl hc⟩
        intro heq
        have h1 : 2 * evenChainM m 1 = t₀.2.2 := congrArg (fun u : T => u.2.2) heq
        have hlt : m < evenChainM m 1 := evenChainM_lt hOdd h5 0
        omega
    · refine ⟨evenChainT_valid hOdd h5 k, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · left
        cases k with
        | zero =>
          refine ⟨t₀, Or.inl rfl, ?_, Or.inr (Or.inr hc.symm)⟩
          intro heq
          have h1 : t₀.2.2 = 2 * evenChainM m 1 := congrArg (fun u : T => u.2.2) heq
          have hlt : m < evenChainM m 1 := evenChainM_lt hOdd h5 0
          omega
        | succ k =>
          refine ⟨evenChainT m k, Or.inr ⟨k, rfl⟩, ?_, Or.inr (Or.inr rfl)⟩
          intro heq
          have h1 : 2 * evenChainM m (k + 1) = 2 * evenChainM m (k + 2) :=
            congrArg (fun u : T => u.2.2) heq
          have hlt : evenChainM m (k + 1) < evenChainM m (k + 2) :=
            evenChainM_lt hOdd h5 (k + 1)
          omega
      · exact Or.inr (evenChainT_mid_stable hOdd h5 k)
      · left
        refine ⟨evenChainT m (k + 1), Or.inr ⟨k + 1, rfl⟩, ?_, Or.inl rfl⟩
        intro heq
        have h1 : 2 * evenChainM m (k + 2) = 2 * evenChainM m (k + 1) :=
          congrArg (fun u : T => u.2.2) heq
        have hlt : evenChainM m (k + 1) < evenChainM m (k + 2) :=
          evenChainM_lt hOdd h5 (k + 1)
        omega
  exact stable_of_supported_ext hF t₀ (Or.inl rfl)

private lemma evenChain_bridge {tₐ t_b : T} {m : ℕ} (hVa : Valid tₐ) (hVb : Valid t_b)
    (hne : tₐ ≠ t_b) (h1 : tₐ.1 = t_b.1) (hc : t_b.2.2 = 2 * m)
    (hOdd : Odd m) (h5 : 5 ≤ m)
    (ha2 : StableInt tₐ.2.1) (ha3 : StableInt tₐ.2.2) (hb2 : StableInt t_b.2.1) :
    Stable tₐ ∧ Stable t_b := by
  let F : Set T := {tₐ, t_b} ∪ Set.range (evenChainT m)
  have hF : ∀ t ∈ F, Valid t ∧ ∀ x, Has t x →
      (∃ s ∈ F, s ≠ t ∧ Has s x) ∨ StableInt x := by
    intro t ht
    rcases ht with (ht | ht) | ⟨k, rfl⟩
    · subst ht
      refine ⟨hVa, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨t_b, Or.inl (Or.inr rfl), hne.symm, Or.inl h1⟩
      · exact Or.inr ha2
      · exact Or.inr ha3
    · rw [Set.mem_singleton_iff] at ht
      subst t
      refine ⟨hVb, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨tₐ, Or.inl (Or.inl rfl), hne, Or.inl h1.symm⟩
      · exact Or.inr hb2
      · left
        refine ⟨evenChainT m 0, Or.inr ⟨0, rfl⟩, ?_, Or.inl hc⟩
        intro heq
        have h1' : 2 * evenChainM m 1 = t_b.2.2 := congrArg (fun u : T => u.2.2) heq
        have hlt : m < evenChainM m 1 := evenChainM_lt hOdd h5 0
        omega
    · refine ⟨evenChainT_valid hOdd h5 k, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · left
        cases k with
        | zero =>
          refine ⟨t_b, Or.inl (Or.inr rfl), ?_, Or.inr (Or.inr hc.symm)⟩
          intro heq
          have h1' : t_b.2.2 = 2 * evenChainM m 1 := congrArg (fun u : T => u.2.2) heq
          have hlt : m < evenChainM m 1 := evenChainM_lt hOdd h5 0
          omega
        | succ k =>
          refine ⟨evenChainT m k, Or.inr ⟨k, rfl⟩, ?_, Or.inr (Or.inr rfl)⟩
          intro heq
          have h1' : 2 * evenChainM m (k + 1) = 2 * evenChainM m (k + 2) :=
            congrArg (fun u : T => u.2.2) heq
          have hlt : evenChainM m (k + 1) < evenChainM m (k + 2) :=
            evenChainM_lt hOdd h5 (k + 1)
          omega
      · exact Or.inr (evenChainT_mid_stable hOdd h5 k)
      · left
        refine ⟨evenChainT m (k + 1), Or.inr ⟨k + 1, rfl⟩, ?_, Or.inl rfl⟩
        intro heq
        have h1' : 2 * evenChainM m (k + 2) = 2 * evenChainM m (k + 1) :=
          congrArg (fun u : T => u.2.2) heq
        have hlt : evenChainM m (k + 1) < evenChainM m (k + 2) :=
          evenChainM_lt hOdd h5 (k + 1)
        omega
  exact ⟨stable_of_supported_ext hF tₐ (Or.inl (Or.inl rfl)),
    stable_of_supported_ext hF t_b (Or.inl (Or.inr rfl))⟩

/-! ### Section 6: Stability of all products u * v (u, v >= 3) -/

private lemma stable_16 : StableInt 16 := by
  have h63 : StableInt 63 := by
    have := stable_mul_of_nonprop (valid_tOdd (k := 3) (by omega))
      (valid_tOdd (k := 4) (by omega)) (nonprop_tOdd (by omega) (by omega) (by omega))
      (Or.inl rfl) (Or.inl rfl)
    simpa [tOdd] using this
  have h65 : StableInt 65 := by
    have := stable_mul_of_nonprop valid_345 valid_51213 (by decide)
      (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    simpa using this
  have h30 : StableInt 30 := by
    have := stable_mul_of_nonprop valid_51213 (valid_tEven (k := 3) (by omega)) (by decide)
      (Or.inl rfl) (Or.inl rfl)
    simpa [tEven] using this
  have h := evenChain_bridge (tₐ := (16, 63, 65)) (t_b := (16, 30, 34)) (m := 17)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (by decide) rfl rfl ⟨8, by decide⟩ (by decide) h63 h65 h30
  exact ⟨(16, 63, 65), h.1, Or.inl rfl⟩

private lemma stable_12_triple : Stable (12, 16, 20) := by
  have h20 : StableInt 20 := stable_mul_four (w := 5) (by omega)
  have h35 : StableInt 35 := by
    have := stable_mul_of_nonprop (valid_tOdd (k := 2) (by omega))
      (valid_tOdd (k := 3) (by omega)) (nonprop_tOdd (by omega) (by omega) (by omega))
      (Or.inl rfl) (Or.inl rfl)
    simpa [tOdd] using this
  have h := oddChain_bridge (tₐ := (12, 16, 20)) (t_b := (12, 35, 37))
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (by decide) rfl ⟨18, by decide⟩ (by decide) stable_16 h20 h35
  exact h.1

private lemma stable_12 : StableInt 12 :=
  ⟨(12, 16, 20), stable_12_triple, Or.inl rfl⟩

private lemma stable_9 : StableInt 9 := by
  have h15 : StableInt 15 := by
    have := stable_mul_of_nonprop valid_345 valid_51213 (by decide)
      (Or.inl rfl) (Or.inl rfl)
    simpa using this
  have h40 : StableInt 40 := stable_mul_four (w := 10) (by omega)
  have h := oddChain_bridge (tₐ := (9, 12, 15)) (t_b := (9, 40, 41))
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (by decide) rfl ⟨20, by decide⟩ (by decide) stable_12 h15 h40
  exact ⟨(9, 12, 15), h.1, Or.inl rfl⟩

private lemma stable_18 : StableInt 18 := by
  have h24 : StableInt 24 := stable_mul_four (w := 6) (by omega)
  have h30 : StableInt 30 := by
    have := stable_mul_of_nonprop valid_51213 (valid_tEven (k := 3) (by omega)) (by decide)
      (Or.inl rfl) (Or.inl rfl)
    simpa [tEven] using this
  have h80 : StableInt 80 := stable_mul_four (w := 20) (by omega)
  have h := evenChain_bridge (tₐ := (18, 24, 30)) (t_b := (18, 80, 82)) (m := 41)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (by decide) rfl rfl ⟨20, by decide⟩ (by decide) h24 h30 h80
  exact ⟨(18, 24, 30), h.1, Or.inl rfl⟩

private lemma stable_odd_sq {j : ℕ} (hj : 2 ≤ j) :
    StableInt ((2 * j + 1) * (2 * j + 1)) := by
  let u := 2 * j + 1
  let K := 2 * j * (j + 1)
  have hu5 : 5 ≤ u := by dsimp [u]; omega
  have hK12 : 12 ≤ K := by dsimp [K]; nlinarith
  let tₐ := mulT (tOdd j) u
  let t_b := tOdd K
  have hVa : Valid tₐ := scaled (valid_tOdd (by omega)) (by omega)
  have hVb : Valid t_b := valid_tOdd (by omega)
  have h1 : tₐ.1 = t_b.1 := by dsimp [tₐ, t_b, mulT, tOdd, u, K]; ring
  have hne : tₐ ≠ t_b := by
    intro heq
    have h3 : tₐ.2.2 = t_b.2.2 := congrArg (fun t : T => t.2.2) heq
    have huK : u < 2 * K := by dsimp [u, K]; nlinarith
    have h3' : u * (K + 1) = 2 * K * (K + 1) + 1 := h3
    nlinarith
  have ha2 : StableInt tₐ.2.1 := by
    obtain ⟨w, hw⟩ := Nat.even_mul_succ_self j |>.two_dvd
    have heq : tₐ.2.1 = 4 * (u * w) := by
      dsimp [tₐ, mulT, tOdd]
      have : 2 * j * (j + 1) = 4 * w := by linarith
      nlinarith
    rw [heq]
    apply stable_mul_four
    have : 6 ≤ j * (j + 1) := by nlinarith
    have : 3 ≤ w := by omega
    nlinarith
  have ha3 : StableInt tₐ.2.2 := by
    have h := stable_mul_of_nonprop (valid_tOdd (k := j) (by omega))
      (valid_tOdd (k := j * (j + 1)) (by nlinarith))
      (nonprop_tOdd (by omega) (by nlinarith) (by nlinarith))
      (Or.inl rfl) (Or.inl rfl)
    have heq : (tOdd j).1 * (tOdd (j * (j + 1))).1 = tₐ.2.2 := by
      dsimp [tₐ, mulT, tOdd, u]; ring
    rwa [← heq]
  have hb2 : StableInt t_b.2.1 := by
    have heq : t_b.2.1 = 4 * (j * (j + 1) * (K + 1)) := by
      dsimp [t_b, tOdd, K]; ring
    rw [heq]
    apply stable_mul_four
    have hjj : 6 ≤ j * (j + 1) := by nlinarith
    nlinarith
  have hOdd : Odd t_b.2.2 := ⟨K * (K + 1), by dsimp [t_b, tOdd]; ring⟩
  have h7 : 7 ≤ t_b.2.2 := by
    change 7 ≤ 2 * K * (K + 1) + 1
    nlinarith
  have h := oddChain_bridge hVa hVb hne h1 hOdd h7 ha2 ha3 hb2
  exact ⟨tₐ, h.1, Or.inl rfl⟩

private lemma stable_two_odd_sq {j : ℕ} (hj : 2 ≤ j) :
    StableInt (2 * (2 * j + 1) * (2 * j + 1)) := by
  let u := 2 * j + 1
  have hu5 : 5 ≤ u := by dsimp [u]; omega
  have hu2 : 25 ≤ u ^ 2 := by nlinarith
  let tₐ := mulT (tEven u) u
  let t_b := tEven (u ^ 2)
  have hVa : Valid tₐ := scaled (valid_tEven (by omega)) (by omega)
  have hVb : Valid t_b := valid_tEven (by omega)
  have h1 : tₐ.1 = t_b.1 := by dsimp [tₐ, t_b, mulT, tEven, u]; ring
  have hne : tₐ ≠ t_b := by
    intro heq
    have h3 : tₐ.2.2 = t_b.2.2 := congrArg (fun t : T => t.2.2) heq
    have h3' : u * (u ^ 2 + 1) = (u ^ 2) ^ 2 + 1 := h3
    nlinarith
  have ha2 : StableInt tₐ.2.1 := by
    have heq : tₐ.2.1 = 4 * (u * (j * (j + 1))) := by
      dsimp [tₐ, mulT, tEven, u]
      have : 1 ≤ (2 * j + 1) ^ 2 := by nlinarith
      zify [this]; ring
    rw [heq]
    apply stable_mul_four
    have hjj : 6 ≤ j * (j + 1) := by nlinarith
    nlinarith
  have ha3 : StableInt tₐ.2.2 := by
    let l := j * (j + 1)
    have h := stable_mul_of_nonprop (valid_tEven (k := 2 * l + 1) (by dsimp [l]; nlinarith))
      (valid_tOdd (k := j) (by omega))
      (nonprop_tEven_odd_tOdd (by dsimp [l]; nlinarith) (by omega) (by dsimp [l]; nlinarith))
      (Or.inl rfl) (Or.inl rfl)
    have heq : (tEven (2 * l + 1)).1 * (tOdd j).1 = tₐ.2.2 := by
      dsimp [tₐ, mulT, tEven, tOdd, u, l]; ring
    rwa [← heq]
  have hb2 : StableInt t_b.2.1 := by
    have heq : t_b.2.1 = 4 * (j * (j + 1) * (u ^ 2 + 1)) := by
      dsimp [t_b, tEven]
      have hu4 : 1 ≤ (u ^ 2) ^ 2 := by nlinarith
      zify [hu4]
      have : (u : ℤ) = 2 * j + 1 := by omega
      rw [this]; ring
    rw [heq]
    apply stable_mul_four
    have hjj : 6 ≤ j * (j + 1) := by nlinarith
    nlinarith
  let K := 2 * j * (j + 1)
  have hK12 : 12 ≤ K := by dsimp [K]; nlinarith
  let m := 2 * K * (K + 1) + 1
  have hc : t_b.2.2 = 2 * m := by
    dsimp [t_b, tEven, m, K, u]; ring
  have hOdd : Odd m := ⟨K * (K + 1), by dsimp [m]; ring⟩
  have h5 : 5 ≤ m := by dsimp [m]; nlinarith
  have h := evenChain_bridge hVa hVb hne h1 hc hOdd h5 ha2 ha3 hb2
  have hmem : 2 * (2 * j + 1) * (2 * j + 1) = tₐ.1 := by
    dsimp [tₐ, mulT, tEven, u]; ring
  exact ⟨tₐ, h.1, Or.inl hmem⟩

private lemma stable_even_mul_odd {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) :
    StableInt ((2 * k) * (2 * j + 1)) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨m, hm⟩
  · have hr1 : 1 ≤ r := by omega
    have heq : (2 * k) * (2 * j + 1) = 4 * (r * (2 * j + 1)) := by rw [hr]; ring
    rw [heq]
    by_cases h12 : r * (2 * j + 1) = 3
    · have : 4 * (r * (2 * j + 1)) = 12 := by omega
      rw [this]; exact stable_12
    · apply stable_mul_four
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · omega
      · nlinarith
  · have hm1 : 1 ≤ m := by omega
    by_cases hne : m ≠ j
    · rw [hm]
      exact stable_mul_of_nonprop (valid_tEven (by omega)) (valid_tOdd hj)
        (nonprop_tEven_odd_tOdd hm1 hj hne) (Or.inl rfl) (Or.inl rfl)
    · push Not at hne
      subst hne
      rw [hm]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simpa using stable_18
      · exact stable_two_odd_sq (by omega)

private lemma stable_mul {u v : ℕ} (hu : 3 ≤ u) (hv : 3 ≤ v) : StableInt (u * v) := by
  rcases Nat.even_or_odd u with ⟨k, hk⟩ | ⟨j, hj⟩
  · have hk2 : 2 ≤ k := by omega
    have hku : u = 2 * k := by omega
    rw [hku]
    rcases Nat.even_or_odd v with ⟨l, hl⟩ | ⟨j, hj⟩
    · have hl2 : 2 ≤ l := by omega
      have hlv : v = 2 * l := by omega
      rw [hlv]
      have heq : (2 * k) * (2 * l) = 4 * (k * l) := by ring
      rw [heq]
      by_cases h16 : k * l = 4
      · rw [h16]; exact stable_16
      · apply stable_mul_four
        have : 4 ≤ k * l := by nlinarith
        omega
    · rw [hj]
      exact stable_even_mul_odd hk2 (by omega)
  · have hj1 : 1 ≤ j := by omega
    rw [hj]
    rcases Nat.even_or_odd v with ⟨k, hk⟩ | ⟨l, hl⟩
    · have hk2 : 2 ≤ k := by omega
      have hkv : v = 2 * k := by omega
      rw [hkv, mul_comm]
      exact stable_even_mul_odd hk2 hj1
    · have hl1 : 1 ≤ l := by omega
      rw [hl]
      by_cases hne : j ≠ l
      · exact stable_mul_of_nonprop (valid_tOdd hj1) (valid_tOdd hl1)
          (nonprop_tOdd hj1 hl1 hne) (Or.inl rfl) (Or.inl rfl)
      · push Not at hne
        subst hne
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · simpa using stable_9
        · exact stable_odd_sq (by omega)

/-! ### Section 7: Unstable base cases and prime classifications -/

private lemma not_stable_0 : ¬ StableInt 0 := by
  rintro ⟨t, ht, hx⟩
  have := pos (ht 0) hx
  omega

private lemma not_stable_1 : ¬ StableInt 1 := by
  rintro ⟨⟨a, b, c⟩, ht, hx⟩
  have h := ht 0
  change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at h
  change 1 = a ∨ 1 = b ∨ 1 = c at hx
  rcases hx with rfl | rfl | rfl
  · have : b < c := by nlinarith
    nlinarith
  · have : a = 1 := by omega
    subst this
    have : c ^ 2 = 2 := by linarith
    have hc : c ≤ 1 ∨ 2 ≤ c := by omega
    rcases hc with h1 | h2 <;> nlinarith
  · nlinarith

private lemma not_stable_2 : ¬ StableInt 2 := by
  rintro ⟨⟨a, b, c⟩, ht, hx⟩
  have h := ht 0
  change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at h
  change 2 = a ∨ 2 = b ∨ 2 = c at hx
  rcases hx with rfl | rfl | rfl
  · have : b < c := by nlinarith
    nlinarith
  · have ha : a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl
    · have : c ^ 2 = 5 := by linarith
      have hc : c ≤ 2 ∨ 3 ≤ c := by omega
      rcases hc with h1 | h2 <;> nlinarith
    · have : c ^ 2 = 8 := by linarith
      have hc : c ≤ 2 ∨ 3 ≤ c := by omega
      rcases hc with h1 | h2 <;> nlinarith
  · have ha : a ≤ 1 := by nlinarith
    have hb : b ≤ 1 := by nlinarith
    nlinarith

private lemma not_stable_4 : ¬ StableInt 4 := by
  apply not_stableInt_of_at_most_one
  have uniq : ∀ t, Valid t → Has t 4 → t = (3, 4, 5) := by
    rintro ⟨a, b, c⟩ hV hx
    change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
    obtain ⟨ha, hab, heq⟩ := hV
    change 4 = a ∨ 4 = b ∨ 4 = c at hx
    rcases hx with rfl | rfl | rfl
    · exfalso
      have hbc : b < c := by nlinarith
      have hle : c - b ≤ 1 := by
        have : (c - b) * (c + b) = 16 := by
          zify [le_of_lt hbc]; nlinarith
        nlinarith
      have hc : c = b + 1 := by omega
      subst hc
      have : 2 * b + 1 = 16 := by linarith
      omega
    · have ha4 : a ≤ 4 := hab
      interval_cases a
      · exfalso
        have hc : c ≤ 4 ∨ 5 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · exfalso
        have hc : c ≤ 4 ∨ 5 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · have hc : c = 5 := by nlinarith
        subst hc; rfl
      · exfalso
        have hc : c ≤ 5 ∨ 6 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
    · exfalso
      have : a ≤ 3 := by nlinarith
      have : b ≤ 3 := by nlinarith
      interval_cases a <;> interval_cases b <;> norm_num at heq
  intro t₁ t₂ h₁ hx₁ h₂ hx₂
  rw [uniq t₁ h₁ hx₁, uniq t₂ h₂ hx₂]

private lemma leg_triple_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {t : T} (hV : Valid t) (hleg : p = t.1 ∨ p = t.2.1) :
    t = (p, (p ^ 2 - 1) / 2, (p ^ 2 + 1) / 2) := by
  obtain ⟨a, b, c⟩ := t
  change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
  have solve_leg : ∀ d : ℕ, 0 < d → p ^ 2 + d ^ 2 = c ^ 2 →
      d = (p ^ 2 - 1) / 2 ∧ c = (p ^ 2 + 1) / 2 := by
    intro d hd heq
    have hdc : d < c := by nlinarith
    have hprod : (c - d) * (c + d) = p ^ 2 := by
      zify [le_of_lt hdc]; nlinarith
    have hdvd : c - d ∣ p ^ 2 := ⟨c + d, hprod.symm⟩
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases k
    · simp only [pow_zero] at hk
      rw [hk, one_mul] at hprod
      omega
    · simp only [pow_one] at hk
      rw [hk] at hprod
      have hsum : c + d = p := by
        have : p * (c + d) = p * p := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      omega
    · rw [hk] at hprod
      have hsum : c + d = 1 := by
        have : p ^ 2 * (c + d) = p ^ 2 * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      omega
  rcases hleg with rfl | rfl
  · obtain ⟨hb, hc⟩ := solve_leg b (by omega) hV.2.2
    rw [hb, hc]
  · exfalso
    obtain ⟨ha, _⟩ := solve_leg a hV.1 (by linarith [hV.2.2])
    have hp2 : 2 * p + 3 ≤ p ^ 2 := by nlinarith
    omega

private lemma leg_triple_of_two_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {t : T} (hV : Valid t) (hleg : 2 * p = t.1 ∨ 2 * p = t.2.1) :
    t = (2 * p, p ^ 2 - 1, p ^ 2 + 1) := by
  obtain ⟨a, b, c⟩ := t
  change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
  have solve_leg : ∀ d : ℕ, 0 < d → (2 * p) ^ 2 + d ^ 2 = c ^ 2 →
      d = p ^ 2 - 1 ∧ c = p ^ 2 + 1 := by
    intro d hd heq
    have hdc : d < c := by nlinarith
    have hprod : (c - d) * (c + d) = 4 * p ^ 2 := by
      zify [le_of_lt hdc]; nlinarith
    have heven : 2 ∣ c - d ∧ 2 ∣ c + d := by
      have hpar : (c - d) % 2 = (c + d) % 2 := by omega
      have h2 : 2 ∣ (c - d) * (c + d) := ⟨2 * p ^ 2, by linarith⟩
      rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> omega
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := heven
    have hxy : x * y = p ^ 2 := by
      have : 4 * (x * y) = 4 * p ^ 2 := by
        calc 4 * (x * y) = (2 * x) * (2 * y) := by ring
          _ = (c - d) * (c + d) := by rw [← hx, ← hy]
          _ = 4 * p ^ 2 := hprod
      omega
    have hxlt : x < y := by omega
    have hdvd : x ∣ p ^ 2 := ⟨y, hxy.symm⟩
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases k
    · simp only [pow_zero] at hk
      rw [hk, one_mul] at hxy
      omega
    · simp only [pow_one] at hk
      rw [hk] at hxy
      have hy' : y = p := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      omega
    · rw [hk] at hxy
      have hy' : y = 1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ 2) (by linarith)
      omega
  rcases hleg with rfl | rfl
  · obtain ⟨hb, hc⟩ := solve_leg b (by omega) hV.2.2
    rw [hb, hc]
  · exfalso
    obtain ⟨ha, _⟩ := solve_leg a hV.1 (by linarith [hV.2.2])
    have hp2 : 2 * p + 3 ≤ p ^ 2 := by nlinarith
    omega

private lemma no_hyp_of_prime_mod3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : a ^ 2 + b ^ 2 ≠ p ^ 2 := by
  intro heq
  have hap : a < p := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have hcast : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = ((p ^ 2 : ℕ) : ZMod p) := by
      rw [heq]
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    have := Nat.le_of_dvd ha hdvd
    omega
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
    have hinv : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha0
    have : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hmod
    calc (-1 : ZMod p) = -((a : ZMod p) * (a : ZMod p)⁻¹) ^ 2 := by rw [hinv]; ring
      _ = -((a : ZMod p) ^ 2) * ((a : ZMod p)⁻¹) ^ 2 := by ring
      _ = (b : ZMod p) ^ 2 * ((a : ZMod p)⁻¹) ^ 2 := by rw [← this]
      _ = ((b : ZMod p) * (a : ZMod p)⁻¹) * ((b : ZMod p) * (a : ZMod p)⁻¹) := by ring
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h3

private lemma not_stable_prime_mod3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3) :
    ¬ StableInt p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  apply not_stableInt_of_at_most_one
  intro t₁ t₂ h₁ hx₁ h₂ hx₂
  have hleg1 : p = t₁.1 ∨ p = t₁.2.1 := by
    rcases hx₁ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; exact no_hyp_of_prime_mod3 hp h3 h₁.1 h₁.2.1 (by rw [h]; exact h₁.2.2)
  have hleg2 : p = t₂.1 ∨ p = t₂.2.1 := by
    rcases hx₂ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; exact no_hyp_of_prime_mod3 hp h3 h₂.1 h₂.2.1 (by rw [h]; exact h₂.2.2)
  rw [leg_triple_of_prime hp hp3 h₁ hleg1, leg_triple_of_prime hp hp3 h₂ hleg2]

private lemma even_legs_of_even_hyp {a b m : ℕ} (heq : a ^ 2 + b ^ 2 = (2 * m) ^ 2) :
    2 ∣ a ∧ 2 ∣ b := by
  have h4 : (a ^ 2 + b ^ 2) % 4 = 0 := by
    have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hsq : ∀ x : ℕ, x % 2 = 0 → x ^ 2 % 4 = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    rw [hk]
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have hsq1 : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 4 = 1 := by
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · exact ⟨by omega, by omega⟩
  · exfalso; have := hsq a ha0; have := hsq1 b hb1; omega
  · exfalso; have := hsq1 a ha1; have := hsq b hb0; omega
  · exfalso; have := hsq1 a ha1; have := hsq1 b hb1; omega

private lemma not_stable_two_prime_mod3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3) :
    ¬ StableInt (2 * p) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  apply not_stableInt_of_at_most_one
  have nohyp : ∀ t, Valid t → 2 * p = t.2.2 → False := by
    rintro ⟨a, b, c⟩ hV hcp
    change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
    obtain ⟨ha, hab, heq⟩ := hV
    dsimp at hcp
    rw [← hcp] at heq
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := even_legs_of_even_hyp heq
    exact no_hyp_of_prime_mod3 hp h3 (a := a') (b := b') (by omega) (by omega) (by nlinarith)
  intro t₁ t₂ h₁ hx₁ h₂ hx₂
  have hleg1 : 2 * p = t₁.1 ∨ 2 * p = t₁.2.1 := by
    rcases hx₁ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (nohyp t₁ h₁)
  have hleg2 : 2 * p = t₂.1 ∨ 2 * p = t₂.2.1 := by
    rcases hx₂ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (nohyp t₂ h₂)
  rw [leg_triple_of_two_prime hp hp3 h₁ hleg1, leg_triple_of_two_prime hp hp3 h₂ hleg2]

private lemma not_stable_8 : ¬ StableInt 8 := by
  intro h8
  have h6 : ¬ StableInt 6 := not_stable_two_prime_mod3 Nat.prime_three (by decide)
  have h2 : ∀ t, Valid t → Has t 8 → t = (6, 8, 10) ∨ t = (8, 15, 17) := by
    rintro ⟨a, b, c⟩ hV hx
    change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
    obtain ⟨ha, hab, heq⟩ := hV
    change 8 = a ∨ 8 = b ∨ 8 = c at hx
    rcases hx with rfl | rfl | rfl
    · right
      have hbc : b < c := by nlinarith
      have hprod : (c - b) * (c + b) = 64 := by zify [le_of_lt hbc]; nlinarith
      have hle : c - b ≤ 3 := by nlinarith
      have hpos : 1 ≤ c - b := by omega
      interval_cases hcb : c - b
      · exfalso
        have hsum : c + b = 64 := by nlinarith
        omega
      · have hsum : c + b = 32 := by nlinarith
        have hb : b = 15 := by omega
        have hc : c = 17 := by omega
        subst hb; subst hc; rfl
      · exfalso; omega
    · left
      have ha8 : a ≤ 8 := hab
      interval_cases a
      · exfalso; have hc : c ≤ 8 ∨ 9 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · exfalso; have hc : c ≤ 8 ∨ 9 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · exfalso; have hc : c ≤ 8 ∨ 9 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · exfalso; have hc : c ≤ 8 ∨ 9 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · exfalso; have hc : c ≤ 9 ∨ 10 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · have hc : c = 10 := by nlinarith
        subst hc; rfl
      · exfalso; have hc : c ≤ 10 ∨ 11 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
      · exfalso; have hc : c ≤ 11 ∨ 12 ≤ c := by omega
        rcases hc with h1 | h2 <;> nlinarith
    · exfalso
      have : a ≤ 7 := by nlinarith
      have : b ≤ 7 := by nlinarith
      interval_cases a <;> interval_cases b <;> norm_num at heq
  have hst := (stable_both_of_only_two (by decide) h2 h8).1
  exact h6 ⟨(6, 8, 10), hst, Or.inl rfl⟩

/-! ### Section 8: Part 1 of main (Question 1) -/

private lemma part1 : ∀ x, StableInt x → HasGridCycle x := by
  intro x ⟨t, ht, hx⟩
  obtain ⟨y, hy, w, rfl⟩ := leg (ht 0)
  have hconn : Connected x (4 * w) :=
    Relation.ReflTransGen.single ⟨t, ht, hx, hy⟩
  have hst : StableInt (4 * w) := ⟨t, ht, hy⟩
  have hw3 : 3 ≤ w := by
    by_contra hlt
    have : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact not_stable_0 hst
    · exact not_stable_4 hst
    · exact not_stable_8 hst
  apply hasGridCycle_of_connected hconn
  by_cases hw3' : w = 3
  · subst hw3'
    have h12_20 : Connected 12 20 :=
      Relation.ReflTransGen.single ⟨(12, 16, 20), stable_12_triple,
        Or.inl rfl, Or.inr (Or.inr rfl)⟩
    exact hasGridCycle_of_connected h12_20 (grid_mul_four (w := 5) (by omega)).1
  by_cases hw4' : w = 4
  · subst hw4'
    have h16_20 : Connected 16 20 :=
      Relation.ReflTransGen.single ⟨(12, 16, 20), stable_12_triple,
        Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    exact hasGridCycle_of_connected h16_20 (grid_mul_four (w := 5) (by omega)).1
  exact (grid_mul_four (by omega)).1

/-! ### Section 9: Primes p = 1 (mod 4) and 2 * p -/

private lemma sq_add_sq_unique {p r₁ s₁ r₂ s₂ : ℕ} (hp : Nat.Prime p)
    (hs₁ : 0 < s₁) (h₁ : s₁ < r₁) (heq₁ : r₁ ^ 2 + s₁ ^ 2 = p)
    (hs₂ : 0 < s₂) (h₂ : s₂ < r₂) (heq₂ : r₂ ^ 2 + s₂ ^ 2 = p) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1Z : (r₁ : ℤ) ^ 2 + (s₁ : ℤ) ^ 2 = p := by exact_mod_cast heq₁
  have h2Z : (r₂ : ℤ) ^ 2 + (s₂ : ℤ) ^ 2 = p := by exact_mod_cast heq₂
  have hbrah : ((r₁ : ℤ) * s₂ + r₂ * s₁) ^ 2 + ((r₁ : ℤ) * r₂ - s₁ * s₂) ^ 2 = (p : ℤ) ^ 2 := by
    calc ((r₁ : ℤ) * s₂ + r₂ * s₁) ^ 2 + ((r₁ : ℤ) * r₂ - s₁ * s₂) ^ 2
        = ((r₁ : ℤ) ^ 2 + s₁ ^ 2) * ((r₂ : ℤ) ^ 2 + s₂ ^ 2) := by ring
      _ = (p : ℤ) ^ 2 := by rw [h1Z, h2Z]; ring
  have hmul : ((r₁ : ℤ) * s₂ - r₂ * s₁) * ((r₁ : ℤ) * s₂ + r₂ * s₁) =
      (p : ℤ) * ((s₂ : ℤ) ^ 2 - s₁ ^ 2) := by
    calc ((r₁ : ℤ) * s₂ - r₂ * s₁) * ((r₁ : ℤ) * s₂ + r₂ * s₁)
        = ((r₁ : ℤ) ^ 2 + s₁ ^ 2) * s₂ ^ 2 - ((r₂ : ℤ) ^ 2 + s₂ ^ 2) * s₁ ^ 2 := by ring
      _ = (p : ℤ) * ((s₂ : ℤ) ^ 2 - s₁ ^ 2) := by rw [h1Z, h2Z]; ring
  have hdvd : (p : ℤ) ∣ ((r₁ : ℤ) * s₂ - r₂ * s₁) * ((r₁ : ℤ) * s₂ + r₂ * s₁) :=
    ⟨(s₂ : ℤ) ^ 2 - s₁ ^ 2, hmul⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr₁0 : (0 : ℤ) < r₁ := by omega
  have hs₁0 : (0 : ℤ) < s₁ := by omega
  have hr₂0 : (0 : ℤ) < r₂ := by omega
  have hs₂0 : (0 : ℤ) < s₂ := by omega
  have hsum_pos : (0 : ℤ) < (r₁ : ℤ) * s₂ + r₂ * s₁ := by
    nlinarith only [hr₁0, hs₁0, hr₂0, hs₂0]
  have hsum_le : (r₁ : ℤ) * s₂ + r₂ * s₁ ≤ p := by
    nlinarith only [hbrah, hsum_pos, hp0]
  have hdvd_diff : (p : ℤ) ∣ (r₁ : ℤ) * s₂ - r₂ * s₁ := by
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := h
      have hk1 : 1 ≤ k := by nlinarith only [hk, hsum_pos, hp0]
      have heqp : (r₁ : ℤ) * s₂ + r₂ * s₁ = p := by nlinarith only [hk, hk1, hsum_le, hp0]
      have hzero : (r₁ : ℤ) * r₂ - s₁ * s₂ = 0 := by nlinarith only [hbrah, heqp]
      have h₁Z : (s₁ : ℤ) < r₁ := by exact_mod_cast h₁
      have h₂Z : (s₂ : ℤ) < r₂ := by exact_mod_cast h₂
      nlinarith only [hzero, hs₁0, hs₂0, h₁Z, h₂Z]
  have hdiff_eq : (r₁ : ℤ) * s₂ = r₂ * s₁ := by
    obtain ⟨k, hk⟩ := hdvd_diff
    have hlt1 : (r₁ : ℤ) * s₂ - r₂ * s₁ < p := by nlinarith only [hsum_le, hr₂0, hs₁0]
    have hlt2 : -(p : ℤ) < (r₁ : ℤ) * s₂ - r₂ * s₁ := by nlinarith only [hsum_le, hr₁0, hs₂0]
    have hk0 : k = 0 := by nlinarith only [hk, hlt1, hlt2, hp0]
    rw [hk0, mul_zero] at hk
    linarith
  have hr_eq : (r₁ : ℤ) ^ 2 * p = (r₂ : ℤ) ^ 2 * p := by
    calc (r₁ : ℤ) ^ 2 * p = (r₁ : ℤ) ^ 2 * ((r₂ : ℤ) ^ 2 + s₂ ^ 2) := by rw [← h2Z]
      _ = (r₁ : ℤ) ^ 2 * r₂ ^ 2 + ((r₁ : ℤ) * s₂) ^ 2 := by ring
      _ = (r₁ : ℤ) ^ 2 * r₂ ^ 2 + ((r₂ : ℤ) * s₁) ^ 2 := by rw [hdiff_eq]
      _ = (r₂ : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + s₁ ^ 2) := by ring
      _ = (r₂ : ℤ) ^ 2 * p := by rw [h1Z]
  have hr2Z : (r₁ : ℤ) ^ 2 = (r₂ : ℤ) ^ 2 := mul_right_cancel₀ (ne_of_gt hp0) hr_eq
  have hr2 : r₁ ^ 2 = r₂ ^ 2 := by exact_mod_cast hr2Z
  have hr : r₁ = r₂ := by nlinarith only [hr2]
  have hs : s₁ = s₂ := by nlinarith only [heq₁, heq₂, hr]
  exact ⟨hr, hs⟩

private lemma exists_sq_add_sq_of_prime_mod1 {p : ℕ} (hp : Nat.Prime p) (h1 : p % 4 = 1) :
    ∃ r s : ℕ, 0 < s ∧ s < r ∧ r ^ 2 + s ^ 2 = p ∧ (r + s) % 2 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hab
    exact hp.not_isSquare ⟨b, by linarith⟩
  have hb0 : b ≠ 0 := by
    intro h0; subst h0; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hab
    exact hp.not_isSquare ⟨a, by linarith⟩
  have hne : a ≠ b := by
    intro heq; subst heq
    have h2 : 2 ∣ p := ⟨a ^ 2, by linarith⟩
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2 |>.symm
    omega
  have hpar : ∀ r s : ℕ, r ^ 2 + s ^ 2 = p → (r + s) % 2 = 1 := by
    intro r s hrs
    have hodd : p % 2 = 1 := by omega
    have hr2 : r % 2 = 0 ∨ r % 2 = 1 := by omega
    have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hr2 with hr | hr <;> rcases hs2 with hs | hs
    · exfalso
      obtain ⟨x, hx⟩ : ∃ x, r = 2 * x := ⟨r / 2, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, s = 2 * y := ⟨s / 2, by omega⟩
      rw [hx, hy] at hrs
      have : (2 * x) ^ 2 + (2 * y) ^ 2 = 2 * (2 * x ^ 2 + 2 * y ^ 2) := by ring
      omega
    · omega
    · omega
    · exfalso
      obtain ⟨x, hx⟩ : ∃ x, r = 2 * x + 1 := ⟨r / 2, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, s = 2 * y + 1 := ⟨s / 2, by omega⟩
      rw [hx, hy] at hrs
      have : (2 * x + 1) ^ 2 + (2 * y + 1) ^ 2 =
          2 * (2 * x ^ 2 + 2 * x + 2 * y ^ 2 + 2 * y + 1) := by ring
      omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨b, a, by omega, hlt, by linarith, hpar b a (by linarith)⟩
  · exact ⟨a, b, by omega, hgt, hab, hpar a b hab⟩

private lemma hyp_triple_unique_of_prime {p r s : ℕ} (hp : Nat.Prime p)
    (hs : 0 < s) (hsr : s < r) (hp_eq : r ^ 2 + s ^ 2 = p)
    {t : T} (hV : Valid t) (hc : t.2.2 = p) :
    t = (min (r ^ 2 - s ^ 2) (2 * r * s), max (r ^ 2 - s ^ 2) (2 * r * s), p) := by
  obtain ⟨a, b, c⟩ := t
  change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
  dsimp at hc
  subst c
  have hcop : Nat.Coprime a b := by
    by_contra hnc
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hnc
    have hqa : q ∣ a := dvd_trans hqdvd (Nat.gcd_dvd_left a b)
    have hqb : q ∣ b := dvd_trans hqdvd (Nat.gcd_dvd_right a b)
    have hqp2 : q ∣ p ^ 2 := by
      rw [← hV.2.2]
      exact dvd_add (dvd_trans hqa (dvd_pow_self a (by decide)))
        (dvd_trans hqb (dvd_pow_self b (by decide)))
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hqp2
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    subst q
    have : p ≤ a := Nat.le_of_dvd hV.1 hqa
    nlinarith [hV.2.2, hV.2.1]
  have hpt : PythagoreanTriple (a : ℤ) (b : ℤ) (p : ℤ) := by
    change (a : ℤ) * a + (b : ℤ) * b = (p : ℤ) * p
    have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast hV.2.2
    linarith
  have hgcdZ : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop
  obtain ⟨m, n, hmn, _, _⟩ := hpt.isPrimitiveClassified_of_coprime hgcdZ
  have hsqp : (m ^ 2 + n ^ 2) ^ 2 = (p : ℤ) ^ 2 := by
    rcases hmn with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
    · have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast hV.2.2
      rw [ha', hb'] at this
      linarith
  have hmn_sum : m ^ 2 + n ^ 2 = p := by
    have hp0 : (0 : ℤ) ≤ p := by positivity
    have hmn0 : (0 : ℤ) ≤ m ^ 2 + n ^ 2 := by positivity
    nlinarith
  let r' := m.natAbs
  let s' := n.natAbs
  have hm2 : (r' : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
  have hn2 : (s' : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
  have hrs_eq : r' ^ 2 + s' ^ 2 = p := by
    have : (r' : ℤ) ^ 2 + (s' : ℤ) ^ 2 = p := by rw [hm2, hn2]; exact hmn_sum
    exact_mod_cast this
  have hpos_diff : 0 < m ^ 2 - n ^ 2 ∧ 0 < 2 * m * n := by
    rcases hmn with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact ⟨by rw [← ha']; exact_mod_cast hV.1, by rw [← hb']; exact_mod_cast (show 0 < b by omega)⟩
    · exact ⟨by rw [← hb']; exact_mod_cast (show 0 < b by omega), by rw [← ha']; exact_mod_cast hV.1⟩
  have hs'0 : 0 < s' := by
    by_contra h0
    have hn0 : n = 0 := Int.natAbs_eq_zero.mp (by omega)
    rw [hn0] at hpos_diff
    omega
  have hs'r' : s' < r' := by
    have : (s' : ℤ) ^ 2 < (r' : ℤ) ^ 2 := by rw [hm2, hn2]; linarith [hpos_diff.1]
    have : s' ^ 2 < r' ^ 2 := by exact_mod_cast this
    nlinarith
  obtain ⟨hr_eq, hs_eq⟩ := sq_add_sq_unique hp hs'0 hs'r' hrs_eq hs hsr hp_eq
  have hdiff_nat : (m ^ 2 - n ^ 2) = ((r ^ 2 - s ^ 2 : ℕ) : ℤ) := by
    have : s ^ 2 ≤ r ^ 2 := by nlinarith
    rw [Nat.cast_sub this]
    push_cast
    rw [← hr_eq, ← hs_eq, hm2, hn2]
  have hprod_nat : (2 * m * n) = ((2 * r * s : ℕ) : ℤ) := by
    have hmn_abs : |2 * m * n| = ((2 * r * s : ℕ) : ℤ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2)]
      simp only [← Int.natCast_natAbs]
      change 2 * (r' : ℤ) * (s' : ℤ) = ((2 * r * s : ℕ) : ℤ)
      rw [hr_eq, hs_eq]
      push_cast; ring
    rw [abs_of_pos hpos_diff.2] at hmn_abs
    exact hmn_abs
  rcases hmn with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · have ha_eq : a = r ^ 2 - s ^ 2 := by
      have : (a : ℤ) = ((r ^ 2 - s ^ 2 : ℕ) : ℤ) := by rw [ha', hdiff_nat]
      exact_mod_cast this
    have hb_eq : b = 2 * r * s := by
      have : (b : ℤ) = ((2 * r * s : ℕ) : ℤ) := by rw [hb', hprod_nat]
      exact_mod_cast this
    have hle : r ^ 2 - s ^ 2 ≤ 2 * r * s := by omega
    rw [ha_eq, hb_eq, min_eq_left hle, max_eq_right hle]
  · have ha_eq : a = 2 * r * s := by
      have : (a : ℤ) = ((2 * r * s : ℕ) : ℤ) := by rw [ha', hprod_nat]
      exact_mod_cast this
    have hb_eq : b = r ^ 2 - s ^ 2 := by
      have : (b : ℤ) = ((r ^ 2 - s ^ 2 : ℕ) : ℤ) := by rw [hb', hdiff_nat]
      exact_mod_cast this
    have hle : 2 * r * s ≤ r ^ 2 - s ^ 2 := by omega
    rw [ha_eq, hb_eq, min_eq_right hle, max_eq_left hle]

private lemma valid_hyp_of_sq_add_sq {p r s : ℕ}
    (hs : 0 < s) (hsr : s < r) (hp_eq : r ^ 2 + s ^ 2 = p) :
    Valid (min (r ^ 2 - s ^ 2) (2 * r * s), max (r ^ 2 - s ^ 2) (2 * r * s), p) := by
  have h1 : 0 < r ^ 2 - s ^ 2 := by
    have : s ^ 2 < r ^ 2 := by nlinarith
    omega
  have h2 : 0 < 2 * r * s := by nlinarith
  have hsq : (r ^ 2 - s ^ 2) ^ 2 + (2 * r * s) ^ 2 = p ^ 2 := by
    have hle : s ^ 2 ≤ r ^ 2 := by nlinarith
    zify [hle]
    rw [← hp_eq]
    push_cast; ring
  refine ⟨lt_min h1 h2, min_le_max, ?_⟩
  rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; exact hsq
  · rw [min_eq_right hle, max_eq_left hle]; linarith

private lemma stable_prime_mod1_iff_legs {p r s : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hs : 0 < s) (hsr : s < r) (hp_eq : r ^ 2 + s ^ 2 = p) :
    StableInt p ↔ StableInt (r ^ 2 - s ^ 2) ∧ StableInt (2 * r * s) := by
  let tH : T := (min (r ^ 2 - s ^ 2) (2 * r * s), max (r ^ 2 - s ^ 2) (2 * r * s), p)
  let tL : T := (p, (p ^ 2 - 1) / 2, (p ^ 2 + 1) / 2)
  have hVH : Valid tH := valid_hyp_of_sq_add_sq hs hsr hp_eq
  have hne : tH ≠ tL := by
    intro heq
    have h3 : p = (p ^ 2 + 1) / 2 := congrArg (fun t : T => t.2.2) heq
    have : 2 * p + 2 ≤ p ^ 2 := by nlinarith
    omega
  have honly : ∀ t, Valid t → Has t p → t = tH ∨ t = tL := by
    intro t hV hx
    rcases hx with h | h | h
    · exact Or.inr (leg_triple_of_prime hp (by omega) hV (Or.inl h))
    · exact Or.inr (leg_triple_of_prime hp (by omega) hV (Or.inr h))
    · exact Or.inl (hyp_triple_unique_of_prime hp hs hsr hp_eq hV h.symm)
  constructor
  · intro hpst
    have hstH : Stable tH := (stable_both_of_only_two hne honly hpst).1
    rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
    · refine ⟨⟨tH, hstH, Or.inl (min_eq_left hle).symm⟩,
        ⟨tH, hstH, Or.inr (Or.inl (max_eq_right hle).symm)⟩⟩
    · refine ⟨⟨tH, hstH, Or.inr (Or.inl (max_eq_left hle).symm)⟩,
        ⟨tH, hstH, Or.inl (min_eq_right hle).symm⟩⟩
  · rintro ⟨h1, h2⟩
    have hst1 : StableInt tH.1 := by
      dsimp [tH]; rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
      · rw [min_eq_left hle]; exact h1
      · rw [min_eq_right hle]; exact h2
    have hst2 : StableInt tH.2.1 := by
      dsimp [tH]; rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
      · rw [max_eq_right hle]; exact h2
      · rw [max_eq_left hle]; exact h1
    have hOdd : Odd p := hp.odd_of_ne_two (by omega)
    have hp7 : 7 ≤ p := by
      have : p ≠ 6 := by intro h6; subst h6; exact absurd hp (by decide)
      omega
    have hstH : Stable tH := oddChain_hyp hVH hOdd hp7 hst1 hst2
    exact ⟨tH, hstH, Or.inr (Or.inr rfl)⟩

private lemma not_stable_5 : ¬ StableInt 5 := by
  intro h5
  have honly : ∀ t, Valid t → Has t 5 → t = (3, 4, 5) ∨ t = (5, 12, 13) := by
    intro t hV hx
    rcases hx with h | h | h
    · exact Or.inr (leg_triple_of_prime Nat.prime_five (by omega) hV (Or.inl h))
    · exact Or.inr (leg_triple_of_prime Nat.prime_five (by omega) hV (Or.inr h))
    · left
      have := hyp_triple_unique_of_prime Nat.prime_five (r := 2) (s := 1)
        (by omega) (by omega) (by decide) hV h.symm
      simpa using this
  have hst := (stable_both_of_only_two (by decide) honly h5).1
  exact not_stable_4 ⟨(3, 4, 5), hst, Or.inr (Or.inl rfl)⟩

private lemma not_stable_17 : ¬ StableInt 17 := by
  intro h17
  have hp17 : Nat.Prime 17 := by decide
  have honly : ∀ t, Valid t → Has t 17 → t = (8, 15, 17) ∨ t = (17, 144, 145) := by
    intro t hV hx
    rcases hx with h | h | h
    · exact Or.inr (leg_triple_of_prime hp17 (by omega) hV (Or.inl h))
    · exact Or.inr (leg_triple_of_prime hp17 (by omega) hV (Or.inr h))
    · left
      have := hyp_triple_unique_of_prime hp17 (r := 4) (s := 1)
        (by omega) (by omega) (by decide) hV h.symm
      simpa using this
  have hst := (stable_both_of_only_two (by decide) honly h17).1
  exact not_stable_8 ⟨(8, 15, 17), hst, Or.inl rfl⟩

private lemma stable_two_prime_mod1_iff_legs {p r s : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hs : 0 < s) (hsr : s < r) (hp_eq : r ^ 2 + s ^ 2 = p) :
    StableInt (2 * p) ↔ StableInt (2 * (r ^ 2 - s ^ 2)) ∧ StableInt (4 * r * s) := by
  let tH : T := mulT (min (r ^ 2 - s ^ 2) (2 * r * s), max (r ^ 2 - s ^ 2) (2 * r * s), p) 2
  let tL : T := (2 * p, p ^ 2 - 1, p ^ 2 + 1)
  have hVH : Valid tH := scaled (valid_hyp_of_sq_add_sq hs hsr hp_eq) (by omega)
  have hne : tH ≠ tL := by
    intro heq
    have : 2 * p = p ^ 2 + 1 := congrArg (fun t : T => t.2.2) heq
    nlinarith
  have honly : ∀ t, Valid t → Has t (2 * p) → t = tH ∨ t = tL := by
    intro t hV hx
    rcases hx with h | h | h
    · exact Or.inr (leg_triple_of_two_prime hp hp3 hV (Or.inl h))
    · exact Or.inr (leg_triple_of_two_prime hp hp3 hV (Or.inr h))
    · left
      obtain ⟨a, b, c⟩ := t
      change 0 < a ∧ a ≤ b ∧ a ^ 2 + b ^ 2 = c ^ 2 at hV
      dsimp at h
      subst h
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := even_legs_of_even_hyp hV.2.2
      have hV' : Valid (a', b', p) := by
        dsimp [Valid]
        exact ⟨by omega, by omega, by nlinarith [hV.2.2]⟩
      have huniq := hyp_triple_unique_of_prime hp hs hsr hp_eq hV' rfl
      have h1 : a' = min (r ^ 2 - s ^ 2) (2 * r * s) := congrArg Prod.fst huniq
      have h2 : b' = max (r ^ 2 - s ^ 2) (2 * r * s) := congrArg (fun t : T => t.2.1) huniq
      dsimp [tH, mulT]
      rw [h1, h2]
  constructor
  · intro hpst
    have hstH : Stable tH := (stable_both_of_only_two hne honly hpst).1
    have h4 : 2 * (2 * r * s) = 4 * r * s := by ring
    rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
    · refine ⟨⟨tH, hstH, Or.inl (by dsimp [tH, mulT]; rw [min_eq_left hle])⟩,
        ⟨tH, hstH, Or.inr (Or.inl (by dsimp [tH, mulT]; rw [max_eq_right hle, h4]))⟩⟩
    · refine ⟨⟨tH, hstH, Or.inr (Or.inl (by dsimp [tH, mulT]; rw [max_eq_left hle]))⟩,
        ⟨tH, hstH, Or.inl (by dsimp [tH, mulT]; rw [min_eq_right hle, h4])⟩⟩
  · rintro ⟨h1, h2⟩
    have h4 : 2 * (2 * r * s) = 4 * r * s := by ring
    have hst1 : StableInt tH.1 := by
      dsimp [tH, mulT]; rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
      · rw [min_eq_left hle]; exact h1
      · rw [min_eq_right hle, h4]; exact h2
    have hst2 : StableInt tH.2.1 := by
      dsimp [tH, mulT]; rcases le_total (r ^ 2 - s ^ 2) (2 * r * s) with hle | hle
      · rw [max_eq_right hle, h4]; exact h2
      · rw [max_eq_left hle]; exact h1
    have hOdd : Odd p := hp.odd_of_ne_two (by omega)
    have hp5 : 5 ≤ p := by
      have hne3 : p ≠ 3 := by
        intro h3; subst h3
        have : r ≤ 1 := by nlinarith
        omega
      have hne4 : p ≠ 4 := by
        intro h4'; subst h4'; exact absurd hp (by decide)
      omega
    have hstH : Stable tH := evenChain_hyp hVH rfl hOdd hp5 hst1 hst2
    exact ⟨tH, hstH, Or.inr (Or.inr rfl)⟩

private lemma not_stable_10 : ¬ StableInt 10 := by
  intro h10
  have h := (stable_two_prime_mod1_iff_legs Nat.prime_five (by omega) (r := 2) (s := 1)
    (by omega) (by omega) (by decide)).mp h10
  exact not_stable_8 h.2

private lemma sqrt_2p_sub_1_iff {p r s : ℕ} (hp : Nat.Prime p)
    (hs : 0 < s) (hsr : s < r) (hp_eq : r ^ 2 + s ^ 2 = p) :
    (Nat.sqrt (2 * p - 1) * Nat.sqrt (2 * p - 1) = 2 * p - 1 ↔ r - s = 1) ∧
    (r - s = 1 → Nat.sqrt (2 * p - 1) = r ^ 2 - s ^ 2) := by
  have hstep : r - s = 1 → Nat.sqrt (2 * p - 1) = r ^ 2 - s ^ 2 := by
    intro h1
    have hr : r = s + 1 := by omega
    have h2p : 2 * p - 1 = (2 * s + 1) * (2 * s + 1) := by
      have : 2 * p = (2 * s + 1) * (2 * s + 1) + 1 := by
        rw [← hp_eq, hr]; ring
      omega
    have hdiff : r ^ 2 - s ^ 2 = 2 * s + 1 := by
      rw [hr]
      have : s ^ 2 ≤ (s + 1) ^ 2 := by nlinarith
      zify [this]; ring
    rw [h2p, Nat.sqrt_eq, hdiff]
  refine ⟨⟨?_, ?_⟩, hstep⟩
  · intro hsq
    set q := Nat.sqrt (2 * p - 1)
    have hq_odd : q % 2 = 1 := by
      have hp1 : 1 ≤ p := hp.one_le
      have hqq : (q * q) % 2 = 1 := by rw [hsq]; omega
      have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hq2 with h0 | h1
      · exfalso
        obtain ⟨k, hk0⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        rw [hk0] at hqq
        have : 2 * k * (2 * k) = 2 * (2 * k ^ 2) := by ring
        omega
      · exact h1
    obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk
      have : q * q = 1 := by rw [hk]
      have : 2 ≤ p := hp.two_le
      omega
    have hp_k : (k + 1) ^ 2 + k ^ 2 = p := by
      have h1 : 2 * p - 1 = (2 * k + 1) * (2 * k + 1) := by rw [← hsq, hk]
      have hp1 : 1 ≤ p := hp.one_le
      have h2p : 2 * p = (2 * k + 1) * (2 * k + 1) + 1 := by omega
      nlinarith
    obtain ⟨hrk, hsk⟩ := sq_add_sq_unique hp hs hsr hp_eq (by omega) (by omega) hp_k
    omega
  · intro h1
    have hq := hstep h1
    have hr : r = s + 1 := by omega
    have hdiff : r ^ 2 - s ^ 2 = 2 * s + 1 := by
      rw [hr]
      have : s ^ 2 ≤ (s + 1) ^ 2 := by nlinarith
      zify [this]; ring
    rw [hq, hdiff]
    have : 2 * p = (2 * s + 1) * (2 * s + 1) + 1 := by rw [← hp_eq, hr]; ring
    omega

private lemma mul_decomp_of_other {n : ℕ}
    (hsmall : ¬ (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8))
    (hnp : ¬ Nat.Prime n)
    (hnp2 : ¬ (n % 2 = 0 ∧ Nat.Prime (n / 2))) :
    ∃ u v, 3 ≤ u ∧ 3 ≤ v ∧ n = u * v := by
  have hn3 : 3 ≤ n := by omega
  have hcomp : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
    by_contra h
    push Not at h
    apply hnp
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun d hd1 hdn hdvd => ?_⟩
    exact absurd hdvd (h d hd1 hdn)
  obtain ⟨d, hd1, hdn, e, rfl⟩ := hcomp
  have he2 : 2 ≤ e := by nlinarith
  by_cases hd3 : 3 ≤ d
  · by_cases he3 : 3 ≤ e
    · exact ⟨d, e, hd3, he3, rfl⟩
    · have he2' : e = 2 := by omega
      subst he2'
      have hd_np : ¬ Nat.Prime d := by
        intro hdp
        apply hnp2
        exact ⟨by omega, by simpa using hdp⟩
      have hd4 : 4 ≤ d := by
        by_contra hlt
        have : d = 3 := by omega
        subst this
        exact hd_np Nat.prime_three
      have hcompd : ∃ a, 1 < a ∧ a < d ∧ a ∣ d := by
        by_contra h
        push Not at h
        apply hd_np
        rw [Nat.prime_def_lt']
        exact ⟨by omega, fun a ha1 had => h a ha1 had⟩
      obtain ⟨a, ha1, had, b, rfl⟩ := hcompd
      have hb2 : 2 ≤ b := by nlinarith
      by_cases ha3 : 3 ≤ a
      · exact ⟨a, b * 2, ha3, by omega, by ring⟩
      · by_cases hb3 : 3 ≤ b
        · exact ⟨a * 2, b, by omega, hb3, by ring⟩
        · exfalso
          have ha2 : a = 2 := by omega
          have hb2' : b = 2 := by omega
          subst ha2; subst hb2'
          exact hsmall (by omega)
  · have hd2 : d = 2 := by omega
    subst hd2
    have he_np : ¬ Nat.Prime e := by
      intro hep
      apply hnp2
      exact ⟨by omega, by simpa using hep⟩
    have he4 : 4 ≤ e := by
      by_contra hlt
      have : e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl
      · exact hsmall (by omega)
      · exact he_np Nat.prime_three
    have hcompe : ∃ a, 1 < a ∧ a < e ∧ a ∣ e := by
      by_contra h
      push Not at h
      apply he_np
      rw [Nat.prime_def_lt']
      exact ⟨by omega, fun a ha1 hae => h a ha1 hae⟩
    obtain ⟨a, ha1, hae, b, rfl⟩ := hcompe
    have hb2 : 2 ≤ b := by nlinarith
    by_cases ha3 : 3 ≤ a
    · exact ⟨a, 2 * b, ha3, by omega, by ring⟩
    · by_cases hb3 : 3 ≤ b
      · exact ⟨2 * a, b, by omega, hb3, by ring⟩
      · exfalso
        have ha2 : a = 2 := by omega
        have hb2' : b = 2 := by omega
        subst ha2; subst hb2'
        exact hsmall (by omega)

/-! ### Section 10: Part 2 of main (Question 2 - correctness of isStableAlg) -/

private lemma part2 : ∀ n, isStableAlg n = true ↔ StableInt n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [isStableAlg]
    dsimp only
    split_ifs with hsmall hn hbad1 hsq1 hn2 hbad2 hsq2
    · simp only [false_iff]
      rcases hsmall with rfl | rfl | rfl | rfl | rfl
      · exact not_stable_0
      · exact not_stable_1
      · exact not_stable_2
      · exact not_stable_4
      · exact not_stable_8
    · simp only [false_iff]
      rcases hbad1 with rfl | rfl | h3
      · exact not_stable_5
      · exact not_stable_17
      · exact not_stable_prime_mod3 hn h3
    · have h1 : n % 4 = 1 := by
        have hodd := hn.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hodd
        omega
      obtain ⟨r, s, hs, hsr, hpeq, hpar⟩ := exists_sq_add_sq_of_prime_mod1 hn h1
      have h2rs_st : StableInt (2 * r * s) := by
        have heven : 2 ∣ r * s := by
          have : r % 2 = 0 ∨ s % 2 = 0 := by omega
          rcases this with hr | hs'
          · exact dvd_mul_of_dvd_left (by omega) s
          · exact dvd_mul_of_dvd_right (by omega) r
        obtain ⟨w, hw⟩ := heven
        have h4w : 2 * r * s = 4 * w := by linarith
        rw [h4w]
        apply stable_mul (by omega)
        have hrs5 : 5 ≤ r * s := by
          by_contra hlt
          have hr4 : r ≤ 4 := by nlinarith
          have hs3 : s ≤ 3 := by omega
          interval_cases r <;> interval_cases s <;> simp_all
        omega
      have ⟨hiff, hqeq⟩ := sqrt_2p_sub_1_iff hn hs hsr hpeq
      have hrs1 : r - s = 1 := hiff.mp hsq1
      have hq_eq : Nat.sqrt (2 * n - 1) = r ^ 2 - s ^ 2 := hqeq hrs1
      have hlt : Nat.sqrt (2 * n - 1) < n := by
        have h2 : 2 ≤ n := hn.two_le
        have hsq : 2 * n ≤ n ^ 2 := by nlinarith
        exact Nat.sqrt_lt'.mpr (by omega)
      rw [ih _ hlt, hq_eq]
      have hn5 : 5 < n := by
        have := hn.two_le
        omega
      rw [stable_prime_mod1_iff_legs hn hn5 hs hsr hpeq]
      exact ⟨fun h => ⟨h, h2rs_st⟩, fun h => h.1⟩
    · simp only [true_iff]
      have h1 : n % 4 = 1 := by
        have hodd := hn.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hodd
        omega
      obtain ⟨r, s, hs, hsr, hpeq, hpar⟩ := exists_sq_add_sq_of_prime_mod1 hn h1
      have h2rs_st : StableInt (2 * r * s) := by
        have heven : 2 ∣ r * s := by
          have : r % 2 = 0 ∨ s % 2 = 0 := by omega
          rcases this with hr | hs'
          · exact dvd_mul_of_dvd_left (by omega) s
          · exact dvd_mul_of_dvd_right (by omega) r
        obtain ⟨w, hw⟩ := heven
        have h4w : 2 * r * s = 4 * w := by linarith
        rw [h4w]
        apply stable_mul (by omega)
        have hrs5 : 5 ≤ r * s := by
          by_contra hlt
          have hr4 : r ≤ 4 := by nlinarith
          have hs3 : s ≤ 3 := by omega
          interval_cases r <;> interval_cases s <;> simp_all
        omega
      have ⟨hiff, _⟩ := sqrt_2p_sub_1_iff hn hs hsr hpeq
      have hrs_ne1 : r - s ≠ 1 := fun h => hsq1 (hiff.mpr h)
      have hrs3 : 3 ≤ r - s := by omega
      have hdiff_st : StableInt (r ^ 2 - s ^ 2) := by
        have hfac : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by
          have h1' : s ≤ r := le_of_lt hsr
          have h2' : s ^ 2 ≤ r ^ 2 := by nlinarith
          zify [h1', h2']; ring
        rw [hfac]
        exact stable_mul hrs3 (by omega)
      have hn5 : 5 < n := by
        have := hn.two_le; omega
      exact (stable_prime_mod1_iff_legs hn hn5 hs hsr hpeq).mpr ⟨hdiff_st, h2rs_st⟩
    · simp only [false_iff]
      have h2p : n = 2 * (n / 2) := by omega
      rw [h2p]
      rcases hbad2 with h5 | h3
      · rw [h5]; exact not_stable_10
      · exact not_stable_two_prime_mod3 hn2.2 h3
    · set p := n / 2
      have h2p : n = 2 * p := by omega
      have hp : Nat.Prime p := hn2.2
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        have : p ≠ 2 := by omega
        omega
      have h1 : p % 4 = 1 := by
        have hodd := hp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hodd
        omega
      obtain ⟨r, s, hs, hsr, hpeq, hpar⟩ := exists_sq_add_sq_of_prime_mod1 hp h1
      have h4rs_st : StableInt (4 * r * s) := by
        have heq : 4 * r * s = 4 * (r * s) := by ring
        rw [heq]
        apply stable_mul (by omega)
        by_contra hlt
        have hr2 : r = 2 := by nlinarith
        have hs1 : s = 1 := by omega
        subst hr2; subst hs1
        simp_all
      have ⟨hiff, hqeq⟩ := sqrt_2p_sub_1_iff hp hs hsr hpeq
      have hrs1 : r - s = 1 := hiff.mp hsq2
      have hq_eq : Nat.sqrt (2 * p - 1) = r ^ 2 - s ^ 2 := hqeq hrs1
      have hlt : 2 * Nat.sqrt (2 * p - 1) < n := by
        have h2 : 2 ≤ p := hp.two_le
        have hsq : 2 * p ≤ p ^ 2 := by nlinarith
        have hq : Nat.sqrt (2 * p - 1) < p := Nat.sqrt_lt'.mpr (by omega)
        omega
      rw [ih _ hlt, hq_eq, h2p]
      rw [stable_two_prime_mod1_iff_legs hp hp3 hs hsr hpeq]
      exact ⟨fun h => ⟨h, h4rs_st⟩, fun h => h.1⟩
    · simp only [true_iff]
      set p := n / 2
      have h2p : n = 2 * p := by omega
      have hp : Nat.Prime p := hn2.2
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        have : p ≠ 2 := by omega
        omega
      have h1 : p % 4 = 1 := by
        have hodd := hp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hodd
        omega
      obtain ⟨r, s, hs, hsr, hpeq, hpar⟩ := exists_sq_add_sq_of_prime_mod1 hp h1
      have h4rs_st : StableInt (4 * r * s) := by
        have heq : 4 * r * s = 4 * (r * s) := by ring
        rw [heq]
        apply stable_mul (by omega)
        by_contra hlt
        have hr2 : r = 2 := by nlinarith
        have hs1 : s = 1 := by omega
        subst hr2; subst hs1
        simp_all
      have ⟨hiff, _⟩ := sqrt_2p_sub_1_iff hp hs hsr hpeq
      have hrs_ne1 : r - s ≠ 1 := fun h => hsq2 (hiff.mpr h)
      have hrs3 : 3 ≤ r - s := by omega
      have hdiff_st : StableInt (2 * (r ^ 2 - s ^ 2)) := by
        have hfac : 2 * (r ^ 2 - s ^ 2) = (2 * (r - s)) * (r + s) := by
          have h1' : s ≤ r := le_of_lt hsr
          have h2' : s ^ 2 ≤ r ^ 2 := by nlinarith
          zify [h1', h2']; ring
        rw [hfac]
        exact stable_mul (by omega) (by omega)
      rw [h2p]
      exact (stable_two_prime_mod1_iff_legs hp hp3 hs hsr hpeq).mpr ⟨hdiff_st, h4rs_st⟩
    · simp only [true_iff]
      obtain ⟨u, v, hu, hv, rfl⟩ := mul_decomp_of_other hsmall hn hn2
      exact stable_mul hu hv

end OMA.P_mo_349265_c3

theorem OMA.solution : type_of% @OMA.S_mo_349265_c3.main :=
  ⟨OMA.P_mo_349265_c3.part1, OMA.P_mo_349265_c3.part2⟩
