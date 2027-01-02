import OMAStatements.S_arxiv_2108_13406_c2

open OMA.S_arxiv_2108_13406_c2

namespace OMA.P_arxiv_2108_13406_c2

/-- A complete symmetric set without zero sums of five terms gives a Cayley graph as required. -/
theorem cayley {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] (S : Finset X)
    (hneg : ∀ a ∈ S, -a ∈ S)
    (h5 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, a + b + c + d + e ≠ 0)
    (hc : ∀ y : X, y ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, y = a + b + c + d)
    (h3 : ∀ x y z : X, ∃ e ∈ S, e ≠ x ∧ e ≠ y ∧ e ≠ z) :
    ∃ G : SimpleGraph X, IsRegular G ∧ IsC5Saturated G ∧
      G.edgeSet.ncard ≤ Fintype.card X * S.card := by
  have h0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha h
    subst h
    exact h5 0 ha 0 ha 0 ha 0 ha 0 ha (by simp)
  have hthree : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ≠ 0 := by
    intro a ha b hb c hcc h
    refine h5 a ha b hb c hcc a ha (-a) (hneg a ha) ?_
    rw [h]; abel
  let G : SimpleGraph X :=
    { Adj := fun u v => v - u ∈ S
      symm := ⟨fun u v h => by
        have := hneg _ h
        rwa [neg_sub] at this⟩
      loopless := ⟨fun u h => h0 _ h (sub_self u)⟩ }
  have hG : ∀ u v, G.Adj u v ↔ v - u ∈ S := fun u v => Iff.rfl
  refine ⟨G, ⟨S.card, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro v
    have : G.neighborSet v = (fun s => v + s) '' (S : Set X) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, hG, Set.mem_image, Finset.mem_coe]
      constructor
      · intro h
        exact ⟨w - v, h, by abel⟩
      · rintro ⟨s, hs, rfl⟩
        simpa using hs
    rw [this, Set.ncard_image_of_injective _ (add_right_injective v), Set.ncard_coe_finset]
  · rintro ⟨f, -, hf⟩
    have e0 := (hG _ _).1 (hf 0)
    have e1 := (hG _ _).1 (hf 1)
    have e2 := (hG _ _).1 (hf 2)
    have e3 := (hG _ _).1 (hf 3)
    have e4 := (hG _ _).1 (hf 4)
    have r0 : (0 : Fin 5) + 1 = 1 := rfl
    have r1 : (1 : Fin 5) + 1 = 2 := rfl
    have r2 : (2 : Fin 5) + 1 = 3 := rfl
    have r3 : (3 : Fin 5) + 1 = 4 := rfl
    have r4 : (4 : Fin 5) + 1 = 0 := rfl
    rw [r0] at e0; rw [r1] at e1; rw [r2] at e2; rw [r3] at e3; rw [r4] at e4
    exact h5 _ e0 _ e1 _ e2 _ e3 _ e4 (by abel)
  · intro u v huv hnadj
    -- a good representation
    have good : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, v - u = a + b + c + d ∧
        a + b ≠ 0 ∧ b + c ≠ 0 ∧ c + d ≠ 0 := by
      have two : ∀ c ∈ S, ∀ d ∈ S, v - u = c + d →
          ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, v - u = a + b + c + d ∧
        a + b ≠ 0 ∧ b + c ≠ 0 ∧ c + d ≠ 0 := by
        intro c hcS d hd h
        obtain ⟨e, he, e1, e2, e3⟩ := h3 (-c) (-d) d
        refine ⟨c, hcS, e, he, d, hd, -e, hneg e he, by rw [h]; abel, ?_, ?_, ?_⟩
        · intro h'; exact e1 (eq_neg_of_add_eq_zero_right h')
        · intro h'; exact e2 (eq_neg_of_add_eq_zero_left h')
        · intro h'
          apply e3
          have := eq_neg_of_add_eq_zero_left h'
          rw [this]; simp
      rcases hc (v - u) with h | ⟨a, ha, b, hb, c, hcS, d, hd, h⟩
      · exact absurd h hnadj
      · by_cases h1 : a + b = 0
        · exact two c hcS d hd (by rw [h, h1]; abel)
        by_cases h2 : b + c = 0
        · refine two a ha d hd ?_
          rw [h, add_assoc a b c, h2]; abel
        by_cases h4 : c + d = 0
        · refine two a ha b hb ?_
          rw [h, add_assoc (a + b) c d, h4]; abel
        exact ⟨a, ha, b, hb, c, hcS, d, hd, h, h1, h2, h4⟩
    obtain ⟨a, ha, b, hb, c, hcS, d, hd, h, h1, h2, h4⟩ := good
    have hv : v = u + a + b + c + d := by
      have : v = u + (v - u) := by abel
      rw [this, h]; abel
    have a0 := h0 a ha
    have b0 := h0 b hb
    have c0 := h0 c hcS
    have d0 := h0 d hd
    have t1 := hthree a ha b hb c hcS
    have t2 := hthree b hb c hcS d hd
    have t3 : a + b + c + d ≠ 0 := by
      rw [← h]; exact sub_ne_zero.2 huv.symm
    have key : ∀ x y z : X, z ≠ 0 → y = x + z → x ≠ y := by
      intro x y z hz hy hxy
      apply hz
      rw [← hxy] at hy
      simpa using hy.symm
    refine ⟨![u, u + a, u + a + b, u + a + b + c, v], ?_, ?_⟩
    · have n01 : u ≠ u + a := key _ _ a a0 rfl
      have n02 : u ≠ u + a + b := key _ _ (a + b) h1 (by abel)
      have n03 : u ≠ u + a + b + c := key _ _ (a + b + c) t1 (by abel)
      have n12 : u + a ≠ u + a + b := key _ _ b b0 rfl
      have n13 : u + a ≠ u + a + b + c := key _ _ (b + c) h2 (by abel)
      have n14 : u + a ≠ v := key _ _ (b + c + d) t2 (by rw [hv]; abel)
      have n23 : u + a + b ≠ u + a + b + c := key _ _ c c0 rfl
      have n24 : u + a + b ≠ v := key _ _ (c + d) h4 (by rw [hv]; abel)
      have n34 : u + a + b + c ≠ v := key _ _ d d0 hv
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij n01
        | exact absurd hij n02
        | exact absurd hij n03
        | exact absurd hij huv
        | exact absurd hij n12
        | exact absurd hij n13
        | exact absurd hij n14
        | exact absurd hij n23
        | exact absurd hij n24
        | exact absurd hij n34
        | exact absurd hij.symm n01
        | exact absurd hij.symm n02
        | exact absurd hij.symm n03
        | exact absurd hij.symm huv
        | exact absurd hij.symm n12
        | exact absurd hij.symm n13
        | exact absurd hij.symm n14
        | exact absurd hij.symm n23
        | exact absurd hij.symm n24
        | exact absurd hij.symm n34
    · intro i
      rw [SimpleGraph.sup_adj]
      fin_cases i
      · left
        show u + a - u ∈ S
        have : u + a - u = a := by abel
        rwa [this]
      · left
        show u + a + b - (u + a) ∈ S
        have : u + a + b - (u + a) = b := by abel
        rwa [this]
      · left
        show u + a + b + c - (u + a + b) ∈ S
        have : u + a + b + c - (u + a + b) = c := by abel
        rwa [this]
      · left
        show v - (u + a + b + c) ∈ S
        have : v - (u + a + b + c) = d := by rw [hv]; abel
        rwa [this]
      · right
        show (SimpleGraph.edge u v).Adj v u
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
  · have hsub : G.edgeSet ⊆
        (((Finset.univ ×ˢ S).image (fun p : X × X => s(p.1, p.1 + p.2)) : Finset (Sym2 X)) :
          Set (Sym2 X)) := by
      intro e
      induction e using Sym2.ind with
      | _ x y =>
        intro h
        rw [SimpleGraph.mem_edgeSet, hG] at h
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Finset.mem_univ, true_and]
        refine ⟨(x, y - x), h, ?_⟩
        simp
    calc G.edgeSet.ncard ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ _ := Finset.card_image_le
      _ = _ := by rw [Finset.card_product, Finset.card_univ]

/-- The sets used in the recursion. -/
structure Good (M : ℤ) (T : Finset ℤ) : Prop where
  pos : 7 ≤ M
  neg : ∀ a ∈ T, -a ∈ T
  one : (1 : ℤ) ∈ T
  bd : ∀ a ∈ T, 5 * a < M
  five : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, ∀ e ∈ T, a + b + c + d + e ≠ 0
  comp : ∀ y : ℤ, (∃ a ∈ T, M ∣ y - a) ∨
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, M ∣ y - (a + b + c + d)

/-- No zero sum of five terms, modulo n. -/
theorem step_five {M : ℤ} {T : Finset ℤ} (h : Good M T) (Q U : ℤ) (hU : 1 ≤ U)
    (hQ : 0 ≤ Q) (hco : IsCoprime U M)
    {a b c d e : ℤ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T)
    {p : ℤ} (hp : |p| ≤ 5 * Q) (k : ℤ)
    (heq : U * (a + b + c + d + e) + M * p = k * ((5 * Q + 1) * M + U)) : False := by
  have hM := h.pos
  have b1 := h.bd _ ha
  have b2 := h.bd _ hb
  have b3 := h.bd _ hc
  have b4 := h.bd _ hd
  have b5 := h.bd _ he
  have c1 := h.bd _ (h.neg _ ha)
  have c2 := h.bd _ (h.neg _ hb)
  have c3 := h.bd _ (h.neg _ hc)
  have c4 := h.bd _ (h.neg _ hd)
  have c5 := h.bd _ (h.neg _ he)
  have hne := h.five _ ha _ hb _ hc _ hd _ he
  set s := a + b + c + d + e with hs
  have s1 : s < M := by omega
  have s2 : -M < s := by omega
  have hdvd : M ∣ U * (s - k) := ⟨k * (5 * Q + 1) - p, by linear_combination heq⟩
  obtain ⟨r, hr⟩ := hco.symm.dvd_of_dvd_mul_left hdvd
  have hr2 : U * r = k * (5 * Q + 1) - p := by
    have : M * (U * r) = M * (k * (5 * Q + 1) - p) := by
      linear_combination heq - U * hr
    exact mul_left_cancel₀ (by omega) this
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have : U * r < 0 := by nlinarith
    have hr0 : r < 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith
  · subst hk
    have hr0 : r = 0 := by
      by_contra hcon
      rcases lt_or_gt_of_ne hcon with h' | h'
      · nlinarith
      · nlinarith
    subst hr0
    apply hne
    linarith
  · have : 0 < U * r := by nlinarith
    have hr0 : 0 < r := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith

/-- Completeness, modulo n. -/
theorem step_comp {M : ℤ} {T : Finset ℤ} (h : Good M T) (Q U : ℤ) (hU : 1 ≤ U)
    (hQ : 1 ≤ Q) (hco : IsCoprime U M) (hUQ : 8 * U ≤ 15 * Q + 5) (y : ℤ) :
    (∃ a ∈ T, ∃ q, |q| ≤ Q ∧ ((5 * Q + 1) * M + U) ∣ y - (U * a + M * q)) ∨
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, ∃ q, |q| ≤ 4 * Q ∧
      ((5 * Q + 1) * M + U) ∣ y - (U * (a + b + c + d) + M * q) := by
  have hM := h.pos
  set n := (5 * Q + 1) * M + U with hn
  have hnpos : 0 < n := by nlinarith
  -- small representative
  obtain ⟨x, hx1, hx2, j, hj⟩ : ∃ x : ℤ, 2 * x ≤ n ∧ -n ≤ 2 * x ∧ n ∣ y - x := by
    have m1 := Int.emod_nonneg y hnpos.ne'
    have m2 := Int.emod_lt_of_pos y hnpos
    have m3 := Int.emod_add_mul_ediv y n
    by_cases hh : 2 * (y % n) ≤ n
    · exact ⟨y % n, hh, by omega, ⟨y / n, by linarith⟩⟩
    · exact ⟨y % n - n, by omega, by omega, ⟨y / n + 1, by linarith⟩⟩
  obtain ⟨α, β, hab⟩ := hco
  -- x = U z + M w
  have lift : ∀ z, M ∣ x * α - z → ∃ w, x = U * z + M * w := by
    rintro z ⟨r, hr⟩
    exact ⟨x * β + U * r, by linear_combination (-x) * hab + U * hr⟩
  rcases h.comp (x * α) with ⟨a, ha, hda⟩ | ⟨a, ha, b, hb, c, hc, d, hd, hda⟩
  · obtain ⟨w, hw⟩ := lift _ hda
    have b1 := h.bd _ ha
    have c1 := h.bd _ (h.neg _ ha)
    have u1 : U * (5 * a) ≤ U * M := by nlinarith
    have u2 : U * (5 * -a) ≤ U * M := by nlinarith
    have w1 : w ≤ 4 * Q := by
      by_contra hcon
      push Not at hcon
      have : M * (4 * Q + 1) ≤ M * w := by nlinarith
      nlinarith
    have w2 : -(4 * Q) ≤ w := by
      by_contra hcon
      push Not at hcon
      have : M * w ≤ M * (-(4 * Q + 1)) := by nlinarith
      nlinarith
    have hm1 := h.neg _ h.one
    by_cases g1 : w ≤ Q
    · by_cases g2 : -Q ≤ w
      · left
        exact ⟨a, ha, w, abs_le.2 ⟨g2, g1⟩, j, by linear_combination hj + hw⟩
      · right
        refine ⟨a, ha, 1, h.one, 1, h.one, -1, hm1, w + (5 * Q + 1), abs_le.2 ⟨by omega, by omega⟩,
          j - 1, ?_⟩
        linear_combination hj + hw + hn
    · right
      refine ⟨a, ha, -1, hm1, 1, h.one, -1, hm1, w - (5 * Q + 1), abs_le.2 ⟨by omega, by omega⟩,
        j + 1, ?_⟩
      linear_combination hj + hw - hn
  · right
    obtain ⟨w, hw⟩ := lift _ hda
    have b1 := h.bd _ ha
    have c1 := h.bd _ (h.neg _ ha)
    have b2 := h.bd _ hb
    have c2 := h.bd _ (h.neg _ hb)
    have b3 := h.bd _ hc
    have c3 := h.bd _ (h.neg _ hc)
    have b4 := h.bd _ hd
    have c4 := h.bd _ (h.neg _ hd)
    have u1 : U * (5 * (a + b + c + d)) ≤ U * (4 * M - 4) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have u2 : U * (5 * -(a + b + c + d)) ≤ U * (4 * M - 4) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have u3 : M * (8 * U) ≤ M * (15 * Q + 5) := mul_le_mul_of_nonneg_left hUQ (by omega)
    have w1 : w ≤ 4 * Q := by
      by_contra hcon
      push Not at hcon
      have : M * (4 * Q + 1) ≤ M * w := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    have w2 : -(4 * Q) ≤ w := by
      by_contra hcon
      push Not at hcon
      have : M * w ≤ M * (-(4 * Q + 1)) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    exact ⟨a, ha, b, hb, c, hc, d, hd, w, abs_le.2 ⟨w2, w1⟩, j, by linear_combination hj + hw⟩

/-- Split a number of absolute value at most 4Q in four parts of absolute value at most Q. -/
theorem split4 (Q q : ℤ) (hq : |q| ≤ 4 * Q) : ∃ a b c d : ℤ,
    |a| ≤ Q ∧ |b| ≤ Q ∧ |c| ≤ Q ∧ |d| ≤ Q ∧ q = a + b + c + d := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  refine ⟨q / 4, (q + 1) / 4, (q + 2) / 4, (q + 3) / 4, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_le.2 ⟨by omega, by omega⟩
  · exact abs_le.2 ⟨by omega, by omega⟩
  · exact abs_le.2 ⟨by omega, by omega⟩
  · exact abs_le.2 ⟨by omega, by omega⟩
  · omega

theorem good_base : Good 7 {1, -1} := by
  refine ⟨le_refl _, ?_, by simp, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · intro a ha b hb c hc d hd e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd he
    omega
  · intro y
    have p : (1 : ℤ) ∈ ({1, -1} : Finset ℤ) := by simp
    have m : (-1 : ℤ) ∈ ({1, -1} : Finset ℤ) := by simp
    have : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by
      omega
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr ⟨1, p, 1, p, -1, m, -1, m, by omega⟩
    · exact Or.inl ⟨1, p, by omega⟩
    · exact Or.inr ⟨1, p, 1, p, 1, p, -1, m, by omega⟩
    · exact Or.inr ⟨-1, m, -1, m, -1, m, -1, m, by omega⟩
    · exact Or.inr ⟨1, p, 1, p, 1, p, 1, p, by omega⟩
    · exact Or.inr ⟨-1, m, -1, m, -1, m, 1, p, by omega⟩
    · exact Or.inl ⟨-1, m, by omega⟩

theorem good_step {M : ℤ} {T : Finset ℤ} (h : Good M T) :
    ∃ T' : Finset ℤ, Good (6 * M + 1) T' ∧ T'.card ≤ 3 * T.card := by
  have hM := h.pos
  refine ⟨(T ×ˢ Finset.Icc (-1 : ℤ) 1).image (fun p => p.1 + M * p.2), ?_, ?_⟩
  · have mem : ∀ x, x ∈ (T ×ˢ Finset.Icc (-1 : ℤ) 1).image (fun p => p.1 + M * p.2) ↔
        ∃ a ∈ T, ∃ q, |q| ≤ 1 ∧ x = a + M * q := by
      intro x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists, abs_le]
      constructor
      · rintro ⟨a, q, ⟨ha, hq⟩, rfl⟩
        exact ⟨a, ha, q, hq, rfl⟩
      · rintro ⟨a, ha, q, hq, rfl⟩
        exact ⟨a, q, ⟨ha, hq⟩, rfl⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [mem] at hx ⊢
      obtain ⟨a, ha, q, hq, rfl⟩ := hx
      exact ⟨-a, h.neg a ha, -q, by rwa [abs_neg], by ring⟩
    · rw [mem]
      exact ⟨1, h.one, 0, by simp, by ring⟩
    · intro x hx
      rw [mem] at hx
      obtain ⟨a, ha, q, hq, rfl⟩ := hx
      have := h.bd a ha
      have h2 := (abs_le.1 hq).2
      nlinarith
    · intro x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 h0
      rw [mem] at h1 h2 h3 h4 h5
      obtain ⟨a1, ha1, q1, hq1, rfl⟩ := h1
      obtain ⟨a2, ha2, q2, hq2, rfl⟩ := h2
      obtain ⟨a3, ha3, q3, hq3, rfl⟩ := h3
      obtain ⟨a4, ha4, q4, hq4, rfl⟩ := h4
      obtain ⟨a5, ha5, q5, hq5, rfl⟩ := h5
      rw [abs_le] at hq1 hq2 hq3 hq4 hq5
      refine step_five h 1 1 le_rfl (by norm_num) isCoprime_one_left ha1 ha2 ha3 ha4 ha5
        (p := q1 + q2 + q3 + q4 + q5) (abs_le.2 ⟨by omega, by omega⟩) 0 ?_
      linear_combination h0
    · intro y
      have hn : (5 * 1 + 1) * M + 1 = 6 * M + 1 := by ring
      rcases step_comp h 1 1 le_rfl le_rfl isCoprime_one_left (by norm_num) y with
        ⟨a, ha, q, hq, hd⟩ | ⟨a, ha, b, hb, c, hc, d, hd, q, hq, hdv⟩
      · left
        rw [hn, one_mul] at hd
        exact ⟨a + M * q, (mem _).2 ⟨a, ha, q, hq, rfl⟩, hd⟩
      · right
        rw [hn, one_mul] at hdv
        obtain ⟨q1, q2, q3, q4, h1, h2, h3, h4, rfl⟩ := split4 1 q hq
        refine ⟨a + M * q1, (mem _).2 ⟨a, ha, q1, h1, rfl⟩, b + M * q2,
          (mem _).2 ⟨b, hb, q2, h2, rfl⟩, c + M * q3, (mem _).2 ⟨c, hc, q3, h3, rfl⟩,
          d + M * q4, (mem _).2 ⟨d, hd, q4, h4, rfl⟩, ?_⟩
        have e : a + M * q1 + (b + M * q2) + (c + M * q3) + (d + M * q4)
          = a + b + c + d + M * (q1 + q2 + q3 + q4) := by ring
        rw [e]; exact hdv
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Int.card_Icc]
    have e : ((1 : ℤ) + 1 - -1).toNat = 3 := rfl
    rw [e, mul_comm]

theorem good_iter (j : ℕ) : ∃ (M : ℕ) (T : Finset ℤ), Good (M : ℤ) T ∧ 2 ^ j * T.card ≤ M := by
  induction j with
  | zero => exact ⟨7, {1, -1}, good_base, by simp⟩
  | succ j ih =>
    obtain ⟨M, T, h, hc⟩ := ih
    obtain ⟨T', h', hc'⟩ := good_step h
    refine ⟨6 * M + 1, T', by push_cast; exact h', ?_⟩
    calc 2 ^ (j + 1) * T'.card ≤ 2 ^ (j + 1) * (3 * T.card) := Nat.mul_le_mul_left _ hc'
      _ = 6 * (2 ^ j * T.card) := by ring
      _ ≤ 6 * M + 1 := by omega

/-- The graph for n = m t with m coprime to M and m large. -/
theorem final {M : ℕ} {T : Finset ℤ} (h : Good (M : ℤ) T) (K : ℕ) (hK : K * T.card ≤ M)
    (m t : ℕ) (ht : 0 < t) (hco : Nat.Coprime m M) (hm : 5 * M * (3 * M + 3) + M + 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (m * t)), IsRegular G ∧ IsC5Saturated G ∧
      K * G.edgeSet.ncard ≤ (m * t) ^ 2 := by
  have hM := h.pos
  have hM' : 7 ≤ M := by exact_mod_cast hM
  obtain ⟨Q, U, hU1, hU2, hQ, hmQ⟩ : ∃ Q U : ℕ, 1 ≤ U ∧ U ≤ 5 * M ∧ 3 * M + 3 ≤ Q ∧
      m = (5 * Q + 1) * M + U := by
    have hpos : 0 < 5 * M := by omega
    refine ⟨(m - M - 1) / (5 * M), (m - M - 1) % (5 * M) + 1, by omega,
      Nat.mod_lt _ hpos, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hpos]
      have : (3 * M + 3) * (5 * M) = 5 * M * (3 * M + 3) := by ring
      omega
    · have e := Nat.div_add_mod (m - M - 1) (5 * M)
      have e2 : (5 * ((m - M - 1) / (5 * M)) + 1) * M =
        5 * M * ((m - M - 1) / (5 * M)) + M := by ring
      omega
  have hcoU : IsCoprime (U : ℤ) (M : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    rw [hmQ] at hco
    have : Nat.Coprime (U + (5 * Q + 1) * M) M := by rwa [add_comm]
    exact (Nat.coprime_add_mul_right_left U M (5 * Q + 1)).1 this
  have hmZ : (m : ℤ) = (5 * (Q : ℤ) + 1) * M + U := by rw [hmQ]; push_cast; ring
  have hmpos : 0 < m := by omega
  have hnpos : 0 < m * t := Nat.mul_pos hmpos ht
  haveI : NeZero (m * t) := ⟨hnpos.ne'⟩
  -- the connection set
  let S : Finset (ZMod (m * t)) := (T ×ˢ (Finset.Icc (-(Q : ℤ)) Q ×ˢ Finset.range t)).image
    (fun p => (((U : ℤ) * p.1 + M * p.2.1 + m * (p.2.2 : ℤ) : ℤ) : ZMod (m * t)))
  have memS : ∀ x : ℤ, ((x : ZMod (m * t)) ∈ S) ↔
      ∃ a ∈ T, ∃ q : ℤ, |q| ≤ Q ∧ (m : ℤ) ∣ x - (U * a + M * q) := by
    intro x
    simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists,
      Finset.mem_range, abs_le]
    constructor
    · rintro ⟨a, q, i, ⟨ha, hq, hi⟩, he⟩
      refine ⟨a, ha, q, hq, ?_⟩
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
      obtain ⟨r, hr⟩ := he
      push_cast at hr
      exact ⟨t * r + i, by linear_combination hr⟩
    · rintro ⟨a, ha, q, hq, r, hr⟩
      have tpos : (0 : ℤ) < t := by exact_mod_cast ht
      have r1 := Int.emod_nonneg r tpos.ne'
      have r2 := Int.emod_lt_of_pos r tpos
      have r3 := Int.emod_add_mul_ediv r t
      refine ⟨a, q, (r % t).toNat, ⟨ha, hq, by omega⟩, ?_⟩
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.toNat_of_nonneg r1]
      refine ⟨r / t, ?_⟩
      push_cast
      linear_combination hr - (m : ℤ) * r3
  have hcard : S.card ≤ T.card * ((2 * Q + 1) * t) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Int.card_Icc, Finset.card_range]
    have : ((Q : ℤ) + 1 - -(Q : ℤ)).toNat = 2 * Q + 1 := by omega
    rw [this]
  have surj : ∀ y : ZMod (m * t), ∃ x : ℤ, (x : ZMod (m * t)) = y := ZMod.intCast_surjective
  have main := cayley S ?_ ?_ ?_ ?_
  · obtain ⟨G, hr, hs, he⟩ := main
    have hfin : ∃ G : SimpleGraph (ZMod (m * t)), IsRegular G ∧ IsC5Saturated G ∧
        K * G.edgeSet.ncard ≤ (m * t) ^ 2 := by
      refine ⟨G, hr, hs, ?_⟩
      rw [ZMod.card] at he
      have e1 : K * S.card ≤ m * t := by
        calc K * S.card ≤ K * (T.card * ((2 * Q + 1) * t)) := Nat.mul_le_mul_left _ hcard
          _ = (K * T.card) * ((2 * Q + 1) * t) := by ring
          _ ≤ M * ((2 * Q + 1) * t) := Nat.mul_le_mul_right _ hK
          _ = (M * (2 * Q + 1)) * t := by ring
          _ ≤ m * t := by
            apply Nat.mul_le_mul_right
            rw [hmQ]
            nlinarith
      calc K * G.edgeSet.ncard ≤ K * (m * t * S.card) := Nat.mul_le_mul_left _ he
        _ = (m * t) * (K * S.card) := by ring
        _ ≤ (m * t) * (m * t) := Nat.mul_le_mul_left _ e1
        _ = _ := by ring
    revert hfin
    generalize m * t = n at hnpos
    intro hfin
    cases n with
    | zero => exact absurd hnpos (lt_irrefl _)
    | succ k => exact hfin
  · intro y hy
    obtain ⟨x, rfl⟩ := surj y
    rw [memS] at hy
    rw [← Int.cast_neg, memS]
    obtain ⟨a, ha, q, hq, r, hr⟩ := hy
    exact ⟨-a, h.neg a ha, -q, by rwa [abs_neg], -r, by linear_combination -hr⟩
  · intro y1 h1 y2 h2 y3 h3 y4 h4 y5 h5 h0
    obtain ⟨x1, rfl⟩ := surj y1
    obtain ⟨x2, rfl⟩ := surj y2
    obtain ⟨x3, rfl⟩ := surj y3
    obtain ⟨x4, rfl⟩ := surj y4
    obtain ⟨x5, rfl⟩ := surj y5
    rw [memS] at h1 h2 h3 h4 h5
    obtain ⟨a1, ha1, q1, hq1, r1, hr1⟩ := h1
    obtain ⟨a2, ha2, q2, hq2, r2, hr2⟩ := h2
    obtain ⟨a3, ha3, q3, hq3, r3, hr3⟩ := h3
    obtain ⟨a4, ha4, q4, hq4, r4, hr4⟩ := h4
    obtain ⟨a5, ha5, q5, hq5, r5, hr5⟩ := h5
    have h0' : ((x1 + x2 + x3 + x4 + x5 : ℤ) : ZMod (m * t)) = 0 := by
      push_cast; exact h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
    obtain ⟨r, hr⟩ := h0'
    push_cast at hr
    rw [abs_le] at hq1 hq2 hq3 hq4 hq5
    refine step_five h Q U (by exact_mod_cast hU1) (by positivity) hcoU ha1 ha2 ha3 ha4 ha5
      (p := q1 + q2 + q3 + q4 + q5) (abs_le.2 ⟨by omega, by omega⟩)
      (t * r - (r1 + r2 + r3 + r4 + r5)) ?_
    rw [← hmZ]
    linear_combination hr - hr1 - hr2 - hr3 - hr4 - hr5
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    have hUQ : 8 * (U : ℤ) ≤ 15 * Q + 5 := by omega
    rcases step_comp h Q U (by exact_mod_cast hU1) (by omega) hcoU hUQ x with
      ⟨a, ha, q, hq, hd⟩ | ⟨a, ha, b, hb, c, hc, d, hd, q, hq, hdv⟩
    · left
      rw [← hmZ] at hd
      exact (memS x).2 ⟨a, ha, q, hq, hd⟩
    · right
      rw [← hmZ] at hdv
      obtain ⟨q1, q2, q3, q4, h1, h2, h3, h4, rfl⟩ := split4 Q q hq
      obtain ⟨r, hr⟩ := hdv
      refine ⟨((U * a + M * q1 : ℤ) : ZMod (m * t)), (memS _).2 ⟨a, ha, q1, h1, by simp⟩,
        ((U * b + M * q2 : ℤ) : ZMod (m * t)), (memS _).2 ⟨b, hb, q2, h2, by simp⟩,
        ((U * c + M * q3 : ℤ) : ZMod (m * t)), (memS _).2 ⟨c, hc, q3, h3, by simp⟩,
        ((U * d + M * q4 + m * r : ℤ) : ZMod (m * t)),
        (memS _).2 ⟨d, hd, q4, h4, r, by ring⟩, ?_⟩
      rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add]
      congr 1
      linear_combination hr
  · intro x y z
    -- four different elements
    let g : Fin 4 → ZMod (m * t) := fun i => (((U : ℤ) * 1 + M * ((i : ℕ) : ℤ) : ℤ) : ZMod (m * t))
    have gS : ∀ i, g i ∈ S := by
      intro i
      refine (memS _).2 ⟨1, h.one, ((i : ℕ) : ℤ), ?_, by simp⟩
      have := i.2
      rw [abs_le]
      constructor <;> omega
    have ginj : Function.Injective g := by
      intro i k hik
      have hik' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hik
      have hd : ((m * t : ℕ) : ℤ) ∣ (M : ℤ) * (((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := by
        have e : (M : ℤ) * (((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)) =
          (U : ℤ) * 1 + M * ((k : ℕ) : ℤ) - ((U : ℤ) * 1 + M * ((i : ℕ) : ℤ)) := by ring
        rw [e]; exact hik'
      have i2 := i.2
      have k2 := k.2
      have big : (M : ℤ) * 3 < ((m * t : ℕ) : ℤ) := by
        have : M * 3 < m * t := by nlinarith
        exact_mod_cast this
      have hz : (M : ℤ) * (((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hd
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ M)]
        have : |((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)| ≤ 3 := abs_le.2 ⟨by omega, by omega⟩
        nlinarith
      rcases mul_eq_zero.1 hz with h' | h'
      · omega
      · apply Fin.ext; omega
    by_contra hcon
    push Not at hcon
    have hsub : Finset.univ.image g ⊆ ({x, y, z} : Finset (ZMod (m * t))) := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      have := hcon (g i) (gS i)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have c1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ginj] at c1
    have c2 : ({x, y, z} : Finset (ZMod (m * t))).card ≤ 3 := Finset.card_le_three
    simp at c1
    omega

/-- Split n in two factors, each coprime to one of two coprime numbers. -/
theorem split_coprime (M1 M2 : ℕ) (h : Nat.Coprime M1 M2) (n : ℕ) : 0 < n →
    ∃ a b, n = a * b ∧ Nat.Coprime a M1 ∧ Nat.Coprime b M2 := by
  induction n using Nat.recOnMul with
  | zero => intro h0; exact absurd h0 (lt_irrefl _)
  | one => intro _; exact ⟨1, 1, rfl, Nat.coprime_one_left _, Nat.coprime_one_left _⟩
  | prime p hp =>
    intro _
    by_cases h1 : p ∣ M1
    · refine ⟨1, p, (one_mul p).symm, Nat.coprime_one_left _, (Nat.Prime.coprime_iff_not_dvd hp).2 ?_⟩
      intro h2
      have := Nat.dvd_gcd h1 h2
      rw [h] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · exact ⟨p, 1, (mul_one p).symm, (Nat.Prime.coprime_iff_not_dvd hp).2 h1, Nat.coprime_one_left _⟩
  | mul x y hx hy =>
    intro hxy
    obtain ⟨a, b, e1, a1, b1⟩ := hx (Nat.pos_of_mul_pos_right hxy)
    obtain ⟨c, d, e2, c1, d1⟩ := hy (Nat.pos_of_mul_pos_left hxy)
    exact ⟨a * c, b * d, by rw [e1, e2]; ring, Nat.Coprime.mul_left a1 c1, Nat.Coprime.mul_left b1 d1⟩

end OMA.P_arxiv_2108_13406_c2

open OMA.P_arxiv_2108_13406_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13406_c2.main := by
  intro ε hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ε) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨M, T, h, hK⟩ := good_iter j
  obtain ⟨T', h', hc'⟩ := good_step h
  have h2 : Good ((6 * M + 1 : ℕ) : ℤ) T' := by push_cast; exact h'
  have hK2 : 2 ^ j * T'.card ≤ 6 * M + 1 := by
    calc 2 ^ j * T'.card ≤ 2 ^ j * (3 * T.card) := Nat.mul_le_mul_left _ hc'
      _ = 3 * (2 ^ j * T.card) := by ring
      _ ≤ 6 * M + 1 := by omega
  have hcop : Nat.Coprime M (6 * M + 1) := by
    have : Nat.Coprime M (1 + 6 * M) := by
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right M
    rwa [add_comm] at this
  have conv : ∀ n e : ℕ, 2 ^ j * e ≤ n ^ 2 → (e : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    intro n e he
    have he' : (2 : ℝ) ^ j * e ≤ (n : ℝ) ^ 2 := by exact_mod_cast he
    have h1 : 1 < ε * 2 ^ j := by
      rw [div_lt_iff₀ hε] at hj
      linarith
    have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    calc (e : ℝ) ≤ (ε * 2 ^ j) * e := by nlinarith
      _ = ε * (2 ^ j * e) := by ring
      _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left he' hε.le
  set B1 := 5 * M * (3 * M + 3) + M + 1 with hB1
  set B2 := 5 * (6 * M + 1) * (3 * (6 * M + 1) + 3) + (6 * M + 1) + 1 with hB2
  refine ⟨B1 * B2, fun n hn => ?_⟩
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hn
  obtain ⟨a, b, rfl, ha, hb⟩ := split_coprime M (6 * M + 1) hcop n hnpos
  have apos : 0 < a := Nat.pos_of_mul_pos_right hnpos
  have bpos : 0 < b := Nat.pos_of_mul_pos_left hnpos
  by_cases hab : B1 ≤ a
  · obtain ⟨G, g1, g2, g3⟩ := final h (2 ^ j) hK a b bpos ha hab
    exact ⟨G, g1, g2, conv _ _ g3⟩
  · have hbb : B2 ≤ b := by
      by_contra hcon
      push Not at hab hcon
      exact absurd hn (not_le.2 (Nat.mul_lt_mul'' hab hcon))
    rw [mul_comm a b]
    obtain ⟨G, g1, g2, g3⟩ := final h2 (2 ^ j) hK2 b a apos hb hbb
    exact ⟨G, g1, g2, conv _ _ g3⟩
