import OMAStatements.S_mo_334475_c3

/-!
Proof of `mo-334475-c3`: rigorous waiting-time bounds for simplified factoring

Proves every conjunct of `OMA.S_mo_334475_c3.main`:
1. Exact negative hypergeometric expectation over uniform random draw orders without replacement,
   via symmetry of transpositions on `G ∪ {b}` for each bad element `b`.
2. Exact Euler totient full-period identity, general-window prime-factor upper bound, and
   general-window inclusion-exclusion error bounds for distinct primes `p * q` (extending the
   characterization of `mo-334475-c2` to all `k : ℕ` and arbitrary intervals `[m, M]`) and
   prime squares `p * p`.
3. Non-asymptotic step lower bounds for all semiprimes `p * q` (`p ≤ q`, distinct or equal) on
   any window `[m, M]`.
4. Impossibility of `o(sqrt n)` expected runtime (via Bertrand's postulate for balanced semiprimes
   `p < q ≤ 2 * p`), together with explicit proofs that `(log n)^c / sqrt n → 0` and
   `exp(sqrt(log n * log(log n))) / sqrt n → 0`.
5. Sharpness of `sqrt n` via the trial-division urn `[2, Nat.sqrt n]` and full-period urn `[1, n]`.
6. Necessity of a window-size bound via the oracle singleton urn `[n.minFac, n.minFac]`.
-/

namespace OMA.P_mo_334475_c3

open OMA.S_mo_334475_c3 Finset Filter Topology

/-- Exact negative hypergeometric waiting-time expectation under uniform sampling without
replacement from a finite urn `U` with nonempty target subset `G ⊆ U`. -/
lemma expectedWaitingTime_eq (U G : Finset ℕ) (hGU : G ⊆ U) (hGne : G.Nonempty) :
    expectedWaitingTime U G = ((U.card : ℝ) + 1) / ((G.card : ℝ) + 1) := by
  let G' : Finset U := Finset.univ.filter fun x : U => x.1 ∈ G
  let B : Finset U := Finset.univ.filter fun x : U => x.1 ∉ G
  have hG'card : G'.card = G.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro g hg
      exact ⟨⟨g, hGU hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
  have hBGcard : B.card + G'.card = U.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
      (fun x : U => x.1 ∈ G)
    simp only [Finset.card_univ, Fintype.card_coe] at h
    dsimp only [B, G']
    omega
  have hcardP_pos : 0 < Fintype.card (Fin U.card ≃ U) := by
    have heq : Fintype.card (Fin U.card) = Fintype.card U := by
      simp [Fintype.card_coe]
    have hne : Nonempty (Fin U.card ≃ U) := ⟨Fintype.equivOfCardEq heq⟩
    exact Fintype.card_pos
  have hwt : ∀ π : Fin U.card ≃ U,
      waitingTime U G π = 1 + (B.filter fun b => ∀ g ∈ G', π.symm b < π.symm g).card := by
    intro π
    rcases hGne with ⟨g0, hg0⟩
    have hne : (Finset.univ.filter fun i : Fin U.card => (π i).1 ∈ G).Nonempty := by
      refine ⟨π.symm ⟨g0, hGU hg0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hg0
    unfold waitingTime
    rw [dif_pos hne]
    set Sπ := Finset.univ.filter fun i : Fin U.card => (π i).1 ∈ G
    set m := Sπ.min' hne
    have hm_mem : m ∈ Sπ := Finset.min'_mem Sπ hne
    have hm_good : (π m).1 ∈ G := (Finset.mem_filter.mp hm_mem).2
    have hbij : (Finset.Iio m).card = (B.filter fun b => ∀ g ∈ G', π.symm b < π.symm g).card := by
      refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
      · intro j hj
        have hjm : j < m := Finset.mem_Iio.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hgood
          have hjmem : j ∈ Sπ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩
          exact not_le_of_gt hjm (Finset.min'_le Sπ j hjmem)
        · intro g hg
          have hgS : π.symm g ∈ Sπ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa using (Finset.mem_filter.mp hg).2
          have hle : m ≤ π.symm g := Finset.min'_le Sπ (π.symm g) hgS
          simpa using lt_of_lt_of_le hjm hle
      · intro j1 _ j2 _ h
        exact π.injective h
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨_, hlt⟩
        have hpmG' : π m ∈ G' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_good⟩
        have hltm : π.symm b < m := by
          have := hlt (π m) hpmG'
          simpa using this
        exact ⟨π.symm b, Finset.mem_Iio.mpr hltm, π.apply_symm_apply b⟩
    rw [← hbij, Fin.card_Iio, Nat.add_comm]
  have hsymm : ∀ b ∈ B,
      (G.card + 1) * (Finset.univ.filter fun π : Fin U.card ≃ U =>
        ∀ g ∈ G', π.symm b < π.symm g).card = Fintype.card (Fin U.card ≃ U) := by
    intro b hb
    have hb_not : b ∉ G' := by
      intro hmem
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hmem).2
    let S : Finset U := insert b G'
    have hScard : S.card = G.card + 1 := by
      rw [Finset.card_insert_of_notMem hb_not, hG'card]
    let E : U → Finset (Fin U.card ≃ U) :=
      fun s => Finset.univ.filter fun π => ∀ x ∈ S, π.symm s ≤ π.symm x
    have hEb : E b = Finset.univ.filter fun π : Fin U.card ≃ U =>
        ∀ g ∈ G', π.symm b < π.symm g := by
      ext π
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert]
      constructor
      · intro h g hg
        have hle := h g (Or.inr hg)
        have hne_bg : b ≠ g := fun heq => hb_not (heq ▸ hg)
        exact lt_of_le_of_ne hle (fun heq => hne_bg (π.symm.injective heq))
      · intro h x hx
        rcases hx with rfl | hx
        · exact le_rfl
        · exact le_of_lt (h x hx)
    have hEcard : ∀ s ∈ S, (E s).card = (E b).card := by
      intro s hs
      have hbS : b ∈ S := Finset.mem_insert_self b G'
      refine Finset.card_bij (fun π _ => π.trans (Equiv.swap b s)) ?_ ?_ ?_
      · intro π hπ
        have hπ' := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        have hswapx : Equiv.swap b s x ∈ S := by
          by_cases hxb : x = b
          · subst hxb; simpa using hs
          · by_cases hxs : x = s
            · subst hxs; simpa using hbS
            · rw [Equiv.swap_apply_of_ne_of_ne hxb hxs]; exact hx
        have hle := hπ' (Equiv.swap b s x) hswapx
        simpa [Equiv.symm_trans_apply, Equiv.swap_apply_left] using hle
      · intro π1 _ π2 _ h
        have h' := congrArg (fun e : Fin U.card ≃ U => e.trans (Equiv.swap b s)) h
        simpa [Equiv.trans_assoc] using h'
      · intro π hπ
        have hπ' := (Finset.mem_filter.mp hπ).2
        refine ⟨π.trans (Equiv.swap b s), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro x hx
          have hswapx : Equiv.swap b s x ∈ S := by
            by_cases hxb : x = b
            · subst hxb; simpa using hs
            · by_cases hxs : x = s
              · subst hxs; simpa using hbS
              · rw [Equiv.swap_apply_of_ne_of_ne hxb hxs]; exact hx
          have hle := hπ' (Equiv.swap b s x) hswapx
          simpa [Equiv.symm_trans_apply, Equiv.swap_apply_right] using hle
        · ext i
          simp
    have hdisj : (S : Set U).PairwiseDisjoint E := by
      intro s1 hs1 s2 hs2 hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      have hle1 := (Finset.mem_filter.mp h1).2 s2 hs2
      have hle2 := (Finset.mem_filter.mp h2).2 s1 hs1
      exact hne (π.symm.injective (le_antisymm hle1 hle2))
    have hunion : S.biUnion E = Finset.univ := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      have himg_ne : (S.image π.symm).Nonempty := ⟨π.symm b, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
      set m0 := (S.image π.symm).min' himg_ne
      have hm0_mem : m0 ∈ S.image π.symm := Finset.min'_mem _ himg_ne
      rcases Finset.mem_image.mp hm0_mem with ⟨s0, hs0, hπs0⟩
      refine ⟨s0, hs0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro x hx
      rw [hπs0]
      exact Finset.min'_le _ (π.symm x) (Finset.mem_image_of_mem _ hx)
    have htot : Fintype.card (Fin U.card ≃ U) = (S.biUnion E).card := by
      rw [hunion, Finset.card_univ]
    rw [Finset.card_biUnion hdisj] at htot
    have hsumE : ∑ s ∈ S, (E s).card = S.card * (E b).card := by
      rw [Finset.sum_congr rfl hEcard, Finset.sum_const, smul_eq_mul]
    rw [hsumE, hScard, hEb] at htot
    exact htot.symm
  have hsum_nat :
      (G.card + 1) * (∑ π : Fin U.card ≃ U, waitingTime U G π) =
        (U.card + 1) * Fintype.card (Fin U.card ≃ U) := by
    have h1 : ∑ π : Fin U.card ≃ U, waitingTime U G π =
        Fintype.card (Fin U.card ≃ U) +
          ∑ b ∈ B, (Finset.univ.filter fun π : Fin U.card ≃ U =>
            ∀ g ∈ G', π.symm b < π.symm g).card := by
      calc ∑ π : Fin U.card ≃ U, waitingTime U G π
          = ∑ π : Fin U.card ≃ U,
              (1 + (B.filter fun b => ∀ g ∈ G', π.symm b < π.symm g).card) := by
            refine Finset.sum_congr rfl ?_
            intro π _; exact hwt π
        _ = (∑ _π : Fin U.card ≃ U, (1 : ℕ)) +
              ∑ π : Fin U.card ≃ U,
                (B.filter fun b => ∀ g ∈ G', π.symm b < π.symm g).card :=
            Finset.sum_add_distrib
        _ = Fintype.card (Fin U.card ≃ U) +
              ∑ π : Fin U.card ≃ U, ∑ b ∈ B,
                if ∀ g ∈ G', π.symm b < π.symm g then 1 else 0 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.card_filter]
        _ = Fintype.card (Fin U.card ≃ U) +
              ∑ b ∈ B, ∑ π : Fin U.card ≃ U,
                if ∀ g ∈ G', π.symm b < π.symm g then 1 else 0 := by
            rw [Finset.sum_comm]
        _ = Fintype.card (Fin U.card ≃ U) +
              ∑ b ∈ B, (Finset.univ.filter fun π : Fin U.card ≃ U =>
                ∀ g ∈ G', π.symm b < π.symm g).card := by
            simp only [Finset.card_filter]
    rw [h1, Nat.mul_add, Finset.mul_sum]
    have h2 : ∑ b ∈ B, (G.card + 1) * (Finset.univ.filter fun π : Fin U.card ≃ U =>
        ∀ g ∈ G', π.symm b < π.symm g).card = B.card * Fintype.card (Fin U.card ≃ U) := by
      rw [Finset.sum_congr rfl hsymm, Finset.sum_const, smul_eq_mul]
    rw [h2, ← Nat.add_mul]
    have h3 : G.card + 1 + B.card = U.card + 1 := by omega
    rw [h3]
  have hsum_real :
      ((G.card : ℝ) + 1) * (∑ π : Fin U.card ≃ U, (waitingTime U G π : ℝ)) =
        ((U.card : ℝ) + 1) * (Fintype.card (Fin U.card ≃ U) : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hsum_nat
    push_cast at h
    exact h
  have hP_ne : (Fintype.card (Fin U.card ≃ U) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcardP_pos)
  have hG_ne : ((G.card : ℝ) + 1) ≠ 0 := by positivity
  unfold expectedWaitingTime
  rw [div_eq_div_iff hP_ne hG_ne]
  linarith

/-- Number of multiples of `d` in `[m, M]`. -/
def divCount (m M d : ℕ) : ℕ :=
  ((Finset.Icc m M).filter fun k => d ∣ k).card

lemma divCount_zero (M d : ℕ) (_hd : 0 < d) : divCount 0 M d = M / d + 1 := by
  unfold divCount
  have hsplit : Finset.Icc 0 M = insert 0 (Finset.Ioc 0 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Ioc 0 M := by simp
  rw [hsplit, Finset.filter_insert, if_pos (dvd_zero d), Finset.card_insert_of_notMem]
  · rw [Nat.Ioc_filter_dvd_card_eq_div]
  · simp [hnot]

lemma divCount_pos (m M d : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) (_hd : 0 < d) :
    divCount m M d + (m - 1) / d = M / d := by
  unfold divCount
  have hdisj : Disjoint (Finset.Ioc 0 (m - 1)) (Finset.Icc m M) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at h1 h2
    omega
  have hunion : Finset.Ioc 0 (m - 1) ∪ Finset.Icc m M = Finset.Ioc 0 M := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hfilt : ((Finset.Ioc 0 (m - 1)).filter fun k => d ∣ k) ∪
      ((Finset.Icc m M).filter fun k => d ∣ k) =
      (Finset.Ioc 0 M).filter fun k => d ∣ k := by
    rw [← Finset.filter_union, hunion]
  have hdisjF : Disjoint ((Finset.Ioc 0 (m - 1)).filter fun k => d ∣ k)
      ((Finset.Icc m M).filter fun k => d ∣ k) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  have hcard := Finset.card_union_of_disjoint hdisjF
  rw [hfilt, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hcard
  omega

lemma divCount_nat_bounds (m M d : ℕ) (hmM : m ≤ M) (hd : 0 < d) :
    d * divCount m M d + 1 ≤ (Finset.Icc m M).card + d ∧
    (Finset.Icc m M).card + 1 ≤ d * divCount m M d + d := by
  have hN : (Finset.Icc m M).card = M + 1 - m := by simp
  rw [hN]
  have hMdiv := Nat.div_add_mod M d
  have hMmod := Nat.mod_lt M hd
  by_cases hm0 : m = 0
  · subst hm0
    rw [divCount_zero M d hd]
    have : d * (M / d + 1) = d * (M / d) + d := by ring
    omega
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hpos := divCount_pos m M d hm1 hmM hd
    have hmdiv := Nat.div_add_mod (m - 1) d
    have hmmod := Nat.mod_lt (m - 1) hd
    have hmul : d * divCount m M d + d * ((m - 1) / d) = d * (M / d) := by
      rw [← Nat.mul_add, hpos]
    omega

lemma divCount_abs_sub_lt_one (m M d : ℕ) (hmM : m ≤ M) (hd : 0 < d) :
    |(divCount m M d : ℝ) - ((Finset.Icc m M).card : ℝ) / (d : ℝ)| < 1 := by
  rcases divCount_nat_bounds m M d hmM hd with ⟨h1, h2⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1r : (d : ℝ) * (divCount m M d : ℝ) + 1 ≤ ((Finset.Icc m M).card : ℝ) + (d : ℝ) := by
    exact_mod_cast h1
  have h2r : ((Finset.Icc m M).card : ℝ) + 1 ≤ (d : ℝ) * (divCount m M d : ℝ) + (d : ℝ) := by
    exact_mod_cast h2
  rw [abs_lt]
  constructor
  · have : ((Finset.Icc m M).card : ℝ) - (d : ℝ) * (divCount m M d : ℝ) < (d : ℝ) := by linarith
    have hdiv := (div_lt_one hdpos).mpr this
    have hrew : (((Finset.Icc m M).card : ℝ) - (d : ℝ) * (divCount m M d : ℝ)) / (d : ℝ) =
        ((Finset.Icc m M).card : ℝ) / (d : ℝ) - (divCount m M d : ℝ) := by
      field_simp
    rw [hrew] at hdiv
    linarith
  · have : (d : ℝ) * (divCount m M d : ℝ) - ((Finset.Icc m M).card : ℝ) < (d : ℝ) := by linarith
    have hdiv := (div_lt_one hdpos).mpr this
    have hrew : ((d : ℝ) * (divCount m M d : ℝ) - ((Finset.Icc m M).card : ℝ)) / (d : ℝ) =
        (divCount m M d : ℝ) - ((Finset.Icc m M).card : ℝ) / (d : ℝ) := by
      field_simp
    rw [hrew] at hdiv
    linarith

lemma goodIn_full_totient (n : ℕ) (hn : 2 ≤ n) :
    (goodIn 1 n n).card + Nat.totient n + 1 = n := by
  have hI : (Finset.Icc 1 n).card = n := by simp
  have hcop : ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = 1) =
      (Finset.range n).filter (Nat.Coprime n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_iff_gcd_eq_one,
      Nat.gcd_comm n k]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hg⟩
      refine ⟨?_, hg⟩
      rcases lt_or_eq_of_le hkn with hlt | rfl
      · exact hlt
      · rw [Nat.gcd_self] at hg; omega
    · rintro ⟨hkn, hg⟩
      refine ⟨⟨?_, le_of_lt hkn⟩, hg⟩
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Nat.gcd_zero_left] at hg
      omega
  have hmax : ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = n) = {n} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hg⟩
      have hdvd : n ∣ k := hg ▸ Nat.gcd_dvd_left k n
      have hle : n ≤ k := Nat.le_of_dvd (by omega) hdvd
      omega
    · rintro rfl
      exact ⟨⟨by omega, le_rfl⟩, Nat.gcd_self _⟩
  have hpart1 : (goodIn 1 n n) ∪ ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = 1) ∪
      ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = n) = Finset.Icc 1 n := by
    ext k
    simp only [goodIn, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have hg_pos : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_left n (by omega)
      have hg_le : Nat.gcd k n ≤ n := Nat.gcd_le_right k (by omega)
      by_cases h1 : Nat.gcd k n = 1
      · exact Or.inl (Or.inr ⟨hk, h1⟩)
      · by_cases h2 : Nat.gcd k n = n
        · exact Or.inr ⟨hk, h2⟩
        · exact Or.inl (Or.inl ⟨hk, by omega, by omega⟩)
  have hd1 : Disjoint (goodIn 1 n n) ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = 1) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [goodIn, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint ((goodIn 1 n n) ∪ ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = 1))
      ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = n) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [goodIn, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  have hcard := congrArg Finset.card hpart1
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hI, hcop, hmax,
    Finset.card_singleton] at hcard
  have htot : ((Finset.range n).filter (Nat.Coprime n)).card = Nat.totient n := by
    rw [Nat.totient_eq_card_coprime]
  rw [htot] at hcard
  exact hcard

lemma goodIn_le_primeFactors (m M n : ℕ) (hmM : m ≤ M) (hn : 2 ≤ n) :
    ((goodIn m M n).card : ℝ) ≤
      ∑ p ∈ n.primeFactors, (((Finset.Icc m M).card : ℝ) / (p : ℝ) + 1) := by
  have hsub : goodIn m M n ⊆ n.primeFactors.biUnion (fun p => (Finset.Icc m M).filter fun k => p ∣ k) := by
    intro k hk
    simp only [goodIn, Finset.mem_filter] at hk
    rcases hk with ⟨hkI, hg1, _⟩
    let p := (Nat.gcd k n).minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_g : p ∣ Nat.gcd k n := Nat.minFac_dvd _
    have hp_dvd_k : p ∣ k := dvd_trans hp_dvd_g (Nat.gcd_dvd_left k n)
    have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_g (Nat.gcd_dvd_right k n)
    refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hkI, hp_dvd_k⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, by omega⟩
  have hcard_le : (goodIn m M n).card ≤ ∑ p ∈ n.primeFactors, divCount m M p := by
    calc (goodIn m M n).card
        ≤ (n.primeFactors.biUnion (fun p => (Finset.Icc m M).filter fun k => p ∣ k)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ n.primeFactors, ((Finset.Icc m M).filter fun k => p ∣ k).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ n.primeFactors, divCount m M p := rfl
  calc ((goodIn m M n).card : ℝ)
      ≤ ((∑ p ∈ n.primeFactors, divCount m M p : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ p ∈ n.primeFactors, (divCount m M p : ℝ) := by push_cast; rfl
    _ ≤ ∑ p ∈ n.primeFactors, (((Finset.Icc m M).card : ℝ) / (p : ℝ) + 1) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        have hlt := (abs_lt.mp (divCount_abs_sub_lt_one m M p hmM hp_pos)).2
        linarith

/-- Characterization of factor-revealing candidates for distinct primes `p ≠ q`, extending
`mo-334475-c2` to all `k : ℕ` (including `k = 0`). -/
lemma mem_iff_distinct (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (1 < Nat.gcd k (p * q) ∧ Nat.gcd k (p * q) < p * q) ↔
      ((p ∣ k ∨ q ∣ k) ∧ ¬ p * q ∣ k) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [Nat.gcd_zero_left]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    have hg0 : 0 < Nat.gcd k (p * q) := Nat.gcd_pos_of_pos_left _ hk
    have hle : Nat.gcd k (p * q) ≤ p * q := Nat.gcd_le_right _ hpos
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hn
        push Not at hn
        have c1 : Nat.Coprime k p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hn.1)
        have c2 : Nat.Coprime k q := Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hn.2)
        have hcop : Nat.Coprime k (p * q) := Nat.Coprime.mul_right c1 c2
        rw [hcop.gcd_eq_one] at h1
        omega
      · intro hd
        rw [Nat.gcd_eq_right hd] at h2
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rcases h1 with h | h
        · have hd : p ∣ Nat.gcd k (p * q) := Nat.dvd_gcd h (dvd_mul_right p q)
          have := Nat.le_of_dvd hg0 hd
          have := hp.two_le
          omega
        · have hd : q ∣ Nat.gcd k (p * q) := Nat.dvd_gcd h (dvd_mul_left q p)
          have := Nat.le_of_dvd hg0 hd
          have := hq.two_le
          omega
      · rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (h ▸ Nat.gcd_dvd_left k (p * q)) h2

lemma goodIn_distinct_eq (p q m M : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (goodIn m M (p * q)).card + 2 * divCount m M (p * q) =
      divCount m M p + divCount m M q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  set I := Finset.Icc m M
  have hgood : goodIn m M (p * q) =
      (I.filter fun k => p ∣ k ∨ q ∣ k).filter fun k => ¬ p * q ∣ k := by
    unfold goodIn
    rw [Finset.filter_filter]
    refine Finset.filter_congr ?_
    intro k _
    exact mem_iff_distinct p q k hp hq
  set C := I.filter fun k => p ∣ k ∨ q ∣ k
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun k => p * q ∣ k)
  have hC1 : C.filter (fun k => p * q ∣ k) = I.filter (fun k => p * q ∣ k) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr ?_
    intro k _
    exact ⟨fun h => h.2, fun h => ⟨Or.inl (dvd_trans (dvd_mul_right p q) h), h⟩⟩
  have hU : C = (I.filter fun k => p ∣ k) ∪ (I.filter fun k => q ∣ k) := Finset.filter_or _ _ _
  have hInt : (I.filter fun k => p ∣ k) ∩ (I.filter fun k => q ∣ k) =
      I.filter fun k => p * q ∣ k := by
    rw [← Finset.filter_and]
    refine Finset.filter_congr ?_
    intro k _
    exact ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
  have hu := Finset.card_union_add_card_inter (I.filter fun k => p ∣ k) (I.filter fun k => q ∣ k)
  rw [← hU, hInt] at hu
  rw [hC1] at hsplit
  rw [hgood]
  unfold divCount
  change (C.filter fun k => ¬ p * q ∣ k).card + 2 * (I.filter fun k => p * q ∣ k).card =
    (I.filter fun k => p ∣ k).card + (I.filter fun k => q ∣ k).card
  omega

lemma goodIn_distinct_bounds (p q m M : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmM : m ≤ M) :
    |((goodIn m M (p * q)).card : ℝ) -
      ((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ) - 2 / ((p * q : ℕ) : ℝ))| < 4 ∧
    ((goodIn m M (p * q)).card : ℝ) <
      ((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 := by
  have heq : ((goodIn m M (p * q)).card : ℝ) + 2 * (divCount m M (p * q) : ℝ) =
      (divCount m M p : ℝ) + (divCount m M q : ℝ) := by
    exact_mod_cast goodIn_distinct_eq p q m M hp hq hpq
  have hp_err := divCount_abs_sub_lt_one m M p hmM hp.pos
  have hq_err := divCount_abs_sub_lt_one m M q hmM hq.pos
  have hpq_err := divCount_abs_sub_lt_one m M (p * q) hmM (Nat.mul_pos hp.pos hq.pos)
  set N : ℝ := ((Finset.Icc m M).card : ℝ)
  constructor
  · have hrew : ((goodIn m M (p * q)).card : ℝ) -
        N * (1 / (p : ℝ) + 1 / (q : ℝ) - 2 / ((p * q : ℕ) : ℝ)) =
        ((divCount m M p : ℝ) - N / (p : ℝ)) +
        ((divCount m M q : ℝ) - N / (q : ℝ)) -
        2 * ((divCount m M (p * q) : ℝ) - N / ((p * q : ℕ) : ℝ)) := by
      have hmul : N * (1 / (p : ℝ) + 1 / (q : ℝ) - 2 / ((p * q : ℕ) : ℝ)) =
          N / (p : ℝ) + N / (q : ℝ) - 2 * (N / ((p * q : ℕ) : ℝ)) := by ring
      linarith
    rw [hrew]
    have h1 := abs_lt.mp hp_err
    have h2 := abs_lt.mp hq_err
    have h3 := abs_lt.mp hpq_err
    rw [abs_lt]
    constructor <;> linarith
  · have h1 := (abs_lt.mp hp_err).2
    have h2 := (abs_lt.mp hq_err).2
    have hnonneg : (0 : ℝ) ≤ (divCount m M (p * q) : ℝ) := Nat.cast_nonneg _
    have hrew : N * (1 / (p : ℝ) + 1 / (q : ℝ)) = N / (p : ℝ) + N / (q : ℝ) := by ring
    linarith

lemma goodIn_sq_eq (p m M : ℕ) (hp : p.Prime) :
    (goodIn m M (p * p)).card + divCount m M (p * p) = divCount m M p := by
  set I := Finset.Icc m M
  have hgood : goodIn m M (p * p) = (I.filter fun k => p ∣ k).filter fun k => ¬ p * p ∣ k := by
    unfold goodIn
    rw [Finset.filter_filter]
    refine Finset.filter_congr ?_
    intro k _
    have h := mem_iff_distinct p p k hp hp
    simpa [or_self] using h
  set C := I.filter fun k => p ∣ k
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun k => p * p ∣ k)
  have hC1 : C.filter (fun k => p * p ∣ k) = I.filter (fun k => p * p ∣ k) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr ?_
    intro k _
    exact ⟨fun h => h.2, fun h => ⟨dvd_trans (dvd_mul_right p p) h, h⟩⟩
  rw [hC1] at hsplit
  rw [hgood]
  unfold divCount
  change (C.filter fun k => ¬ p * p ∣ k).card + (I.filter fun k => p * p ∣ k).card = C.card
  omega

lemma goodIn_sq_bounds (p m M : ℕ) (hp : p.Prime) (hmM : m ≤ M) :
    |((goodIn m M (p * p)).card : ℝ) -
      ((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) - 1 / ((p * p : ℕ) : ℝ))| < 2 ∧
    ((goodIn m M (p * p)).card : ℝ) <
      ((Finset.Icc m M).card : ℝ) / (p : ℝ) + 1 := by
  have heq : ((goodIn m M (p * p)).card : ℝ) + (divCount m M (p * p) : ℝ) =
      (divCount m M p : ℝ) := by
    exact_mod_cast goodIn_sq_eq p m M hp
  have hp_err := divCount_abs_sub_lt_one m M p hmM hp.pos
  have hpp_err := divCount_abs_sub_lt_one m M (p * p) hmM (Nat.mul_pos hp.pos hp.pos)
  set N : ℝ := ((Finset.Icc m M).card : ℝ)
  constructor
  · have hrew : ((goodIn m M (p * p)).card : ℝ) -
        N * (1 / (p : ℝ) - 1 / ((p * p : ℕ) : ℝ)) =
        ((divCount m M p : ℝ) - N / (p : ℝ)) -
        ((divCount m M (p * p) : ℝ) - N / ((p * p : ℕ) : ℝ)) := by
      have hmul : N * (1 / (p : ℝ) - 1 / ((p * p : ℕ) : ℝ)) =
          N / (p : ℝ) - N / ((p * p : ℕ) : ℝ) := by ring
      linarith
    rw [hrew]
    have h1 := abs_lt.mp hp_err
    have h2 := abs_lt.mp hpp_err
    rw [abs_lt]
    constructor <;> linarith
  · have h1 := (abs_lt.mp hp_err).2
    have hnonneg : (0 : ℝ) ≤ (divCount m M (p * p) : ℝ) := Nat.cast_nonneg _
    linarith

lemma expectedSteps_semiprime_lower (p q m M : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hmM : m ≤ M) (hne : (goodIn m M (p * q)).Nonempty) :
    (((Finset.Icc m M).card : ℝ) + 1) /
      (((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3) <
      expectedSteps m M (p * q) ∧
    min (p : ℝ) ((Finset.Icc m M).card : ℝ) / 5 < expectedSteps m M (p * q) := by
  have hsub : goodIn m M (p * q) ⊆ Finset.Icc m M := Finset.filter_subset _ _
  have hexp : expectedSteps m M (p * q) =
      (((Finset.Icc m M).card : ℝ) + 1) / (((goodIn m M (p * q)).card : ℝ) + 1) :=
    expectedWaitingTime_eq (Finset.Icc m M) (goodIn m M (p * q)) hsub hne
  set N : ℝ := ((Finset.Icc m M).card : ℝ)
  set d : ℝ := ((goodIn m M (p * q)).card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (by simp; omega)
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hd_lt : d < N * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 := by
    by_cases hne_pq : p = q
    · subst hne_pq
      have hsq := (goodIn_sq_bounds p m M hp hmM).2
      have hdivpos : 0 < N / (p : ℝ) := div_pos hNpos hppos
      have hrew : N * (1 / (p : ℝ) + 1 / (p : ℝ)) = N / (p : ℝ) + N / (p : ℝ) := by ring
      linarith
    · exact (goodIn_distinct_bounds p q m M hp hq hne_pq hmM).2
  have hd1_pos : 0 < d + 1 := by positivity
  have hdenom_pos : 0 < N * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3 := by positivity
  have hfirst : (N + 1) / (N * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3) < (N + 1) / (d + 1) := by
    rw [div_lt_div_iff₀ hdenom_pos hd1_pos]
    have hN1 : 0 < N + 1 := by linarith
    nlinarith
  rw [hexp]
  refine ⟨hfirst, ?_⟩
  have h1q_le : 1 / (q : ℝ) ≤ 1 / (p : ℝ) := by
    exact one_div_le_one_div_of_le hppos (by exact_mod_cast hpq)
  have hden_le : N * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3 ≤ 2 * N / (p : ℝ) + 3 := by
    have : N * (1 / (p : ℝ) + 1 / (q : ℝ)) ≤ N * (1 / (p : ℝ) + 1 / (p : ℝ)) := by
      gcongr
    linarith [show N * (1 / (p : ℝ) + 1 / (p : ℝ)) = 2 * N / (p : ℝ) by ring]
  have hmin_le : min (p : ℝ) N / 5 ≤ (N + 1) / (N * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hdenom_pos]
    have hstep1 : min (p : ℝ) N * (N * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3) ≤
        min (p : ℝ) N * (2 * N / (p : ℝ) + 3) := by
      have hmin_nn : 0 ≤ min (p : ℝ) N := le_min (le_of_lt hppos) (le_of_lt hNpos)
      exact mul_le_mul_of_nonneg_left hden_le hmin_nn
    have hstep2 : min (p : ℝ) N * (2 * N / (p : ℝ) + 3) ≤ 5 * (N + 1) := by
      by_cases hle : (p : ℝ) ≤ N
      · rw [min_eq_left hle]
        have hmul : (p : ℝ) * (2 * N / (p : ℝ) + 3) = 2 * N + 3 * (p : ℝ) := by
          field_simp
        linarith
      · have hNlt : N ≤ (p : ℝ) := le_of_not_ge hle
        rw [min_eq_right hNlt]
        have hfrac : N / (p : ℝ) ≤ 1 := (div_le_one hppos).mpr hNlt
        have hmul : N * (2 * N / (p : ℝ) + 3) = 2 * N * (N / (p : ℝ)) + 3 * N := by ring
        nlinarith
    linarith
  exact lt_of_le_of_lt hmin_le hfirst

lemma impossibility_of_little_o_sqrt (f : ℕ → ℝ)
    (hf : Tendsto (fun n : ℕ => f n / Real.sqrt (n : ℝ)) atTop (nhds 0))
    (m M : ℕ → ℕ)
    (hmM : ∀ᶠ n : ℕ in atTop, 2 ≤ n → ¬ n.Prime →
      m n ≤ M n ∧ (goodIn (m n) (M n) n).Nonempty ∧
      5 * f n ≤ ((Finset.Icc (m n) (M n)).card : ℝ))
    (K : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ K ≤ p ∧ p < q ∧ q ≤ 2 * p ∧
      f (p * q) < expectedSteps (m (p * q)) (M (p * q)) (p * q) := by
  have heps : 0 < 1 / (5 * Real.sqrt 2) := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, |f n / Real.sqrt (n : ℝ)| < 1 / (5 * Real.sqrt 2) := by
    have h := (Metric.tendsto_atTop.mp hf) (1 / (5 * Real.sqrt 2)) heps
    rw [Filter.eventually_atTop]
    rcases h with ⟨N1, hN1⟩
    refine ⟨N1, fun n hn => ?_⟩
    have h1 := hN1 n hn
    rw [Real.dist_eq, sub_zero] at h1
    exact h1
  rcases Filter.eventually_atTop.mp hsmall with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.mp hmM with ⟨N2, hN2⟩
  rcases Nat.exists_infinite_primes (max K (max N1 N2) + 2) with ⟨p, hp_ge, hp_prime⟩
  rcases Nat.exists_prime_lt_and_le_two_mul p hp_prime.ne_zero with ⟨q, hq_prime, hpq_lt, hq_le⟩
  refine ⟨p, q, hp_prime, hq_prime, by omega, hpq_lt, hq_le, ?_⟩
  have hn_ge_p : p ≤ p * q := Nat.le_mul_of_pos_right p hq_prime.pos
  have hn_ge_N1 : N1 ≤ p * q := by omega
  have hn_ge_N2 : N2 ≤ p * q := by omega
  have hn2 : 2 ≤ p * q := by
    have := hp_prime.two_le
    omega
  have hn_not_prime : ¬ (p * q).Prime :=
    Nat.not_prime_mul (ne_of_gt hp_prime.one_lt) (ne_of_gt hq_prime.one_lt)
  rcases hN2 (p * q) hn_ge_N2 hn2 hn_not_prime with ⟨hm_le, hgood_ne, hN_ge⟩
  have hstep := (expectedSteps_semiprime_lower p q (m (p * q)) (M (p * q))
    hp_prime hq_prime (le_of_lt hpq_lt) hm_le hgood_ne).2
  have hratio : f (p * q) / Real.sqrt ((p * q : ℕ) : ℝ) < 1 / (5 * Real.sqrt 2) :=
    (abs_lt.mp (hN1 (p * q) hn_ge_N1)).2
  have hsqrt_pos : 0 < Real.sqrt ((p * q : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p * q)
    exact Real.sqrt_pos.mpr this
  have hf_lt_sqrt : 5 * f (p * q) < Real.sqrt ((p * q : ℕ) : ℝ) / Real.sqrt 2 := by
    have h1 := (div_lt_iff₀ hsqrt_pos).mp hratio
    have h2pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hrew : 1 / (5 * Real.sqrt 2) * Real.sqrt ((p * q : ℕ) : ℝ) =
        (Real.sqrt ((p * q : ℕ) : ℝ) / Real.sqrt 2) / 5 := by ring
    rw [hrew] at h1
    linarith
  have hsqrt_le_p : Real.sqrt ((p * q : ℕ) : ℝ) / Real.sqrt 2 ≤ (p : ℝ) := by
    have h2pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [div_le_iff₀ h2pos]
    have hsq : ((p * q : ℕ) : ℝ) ≤ ((p : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hnat : p * q ≤ p * (2 * p) := Nat.mul_le_mul_left p hq_le
      have hreal : ((p * q : ℕ) : ℝ) ≤ ((p * (2 * p) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal ⊢
      linarith
    have hp_nn : 0 ≤ (p : ℝ) * Real.sqrt 2 := by positivity
    calc Real.sqrt ((p * q : ℕ) : ℝ)
        ≤ Real.sqrt (((p : ℝ) * Real.sqrt 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (p : ℝ) * Real.sqrt 2 := Real.sqrt_sq hp_nn
  have h5f_le_min : 5 * f (p * q) ≤ min (p : ℝ) ((Finset.Icc (m (p * q)) (M (p * q))).card : ℝ) :=
    le_min (le_of_lt (lt_of_lt_of_le hf_lt_sqrt hsqrt_le_p)) hN_ge
  linarith

lemma tendsto_log_rpow_div_sqrt (c : ℝ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ c / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop c (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hcomp := h.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr ?_
  intro n
  simp [Real.sqrt_eq_rpow]

lemma tendsto_subexp_div_sqrt :
    Tendsto
      (fun n : ℕ =>
        Real.exp (Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) /
          Real.sqrt (n : ℝ))
      atTop (nhds 0) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => 1 / (1 + Real.log (n : ℝ) / 4)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ) / 4) atTop atTop := by
      have hdiv : Tendsto (fun n : ℕ => Real.log (n : ℝ) / 4) atTop atTop :=
        hlog_top.atTop_div_const (by norm_num : (0 : ℝ) < 4)
      exact tendsto_atTop_add_const_left atTop 1 hdiv
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
  refine squeeze_zero' ?_ ?_ hdom
  · refine Eventually.of_forall ?_
    intro n
    positivity
  · have hbig : ∀ᶠ n : ℕ in atTop, (256 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog_top.eventually (Filter.eventually_ge_atTop (256 : ℝ))
    filter_upwards [hbig, Filter.eventually_ge_atTop 1] with n hlog256 hn1
    set x : ℝ := Real.log (n : ℝ)
    have hx_pos : 0 < x := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set u : ℝ := Real.sqrt (Real.sqrt x)
    have hu4 : u ^ 4 = x := by
      have h1 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (Real.sqrt x) ^ 2 := by rw [h1]
        _ = x := Real.sq_sqrt (le_of_lt hx_pos)
    have hu_ge : (4 : ℝ) ≤ u := by
      have h16 : (16 : ℝ) ≤ Real.sqrt x := by
        rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hu_pos : 0 < u := by linarith
    have hlogx_le : Real.log x ≤ 4 * u := by
      rw [← hu4, Real.log_pow]
      have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      push_cast
      linarith
    have hmul_le : x * Real.log x ≤ (x / 4) ^ 2 := by
      have hu2 : (16 : ℝ) ≤ u ^ 2 := by nlinarith
      have hu3 : (64 : ℝ) ≤ u ^ 3 := by nlinarith
      have h1 : x * Real.log x ≤ u ^ 4 * (4 * u) := by
        calc x * Real.log x ≤ x * (4 * u) := mul_le_mul_of_nonneg_left hlogx_le (le_of_lt hx_pos)
          _ = u ^ 4 * (4 * u) := by rw [hu4]
      have h2 : u ^ 4 * (4 * u) ≤ (u ^ 4 / 4) ^ 2 := by
        have hdiff : (u ^ 4 / 4) ^ 2 - u ^ 4 * (4 * u) = u ^ 5 * (u ^ 3 - 64) / 16 := by ring
        have hnn : 0 ≤ u ^ 5 * (u ^ 3 - 64) / 16 := by
          have : 0 ≤ u ^ 3 - 64 := by linarith
          positivity
        linarith
      rw [hu4] at h1 h2
      linarith
    have hsqrt_le : Real.sqrt (x * Real.log x) ≤ x / 4 := by
      calc Real.sqrt (x * Real.log x)
          ≤ Real.sqrt ((x / 4) ^ 2) := Real.sqrt_le_sqrt hmul_le
        _ = x / 4 := Real.sqrt_sq (by linarith)
    have hsqrt_n : Real.sqrt (n : ℝ) = Real.exp (x / 2) := by
      have hexpx : Real.exp x = (n : ℝ) := Real.exp_log hn_pos
      rw [← hexpx]
      have hsq : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have hexp_le : Real.exp (Real.sqrt (x * Real.log x)) ≤ Real.exp (x / 4) :=
      Real.exp_le_exp.mpr hsqrt_le
    have hstep1 : Real.exp (Real.sqrt (x * Real.log x)) / Real.sqrt (n : ℝ) ≤
        1 / Real.exp (x / 4) := by
      rw [hsqrt_n]
      have hmul : Real.exp (x / 2) = Real.exp (x / 4) * Real.exp (x / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hmul, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      nlinarith [Real.exp_pos (x / 4)]
    have hstep2 : 1 / Real.exp (x / 4) ≤ 1 / (1 + x / 4) := by
      have hadd : x / 4 + 1 ≤ Real.exp (x / 4) := Real.add_one_le_exp (x / 4)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    exact le_trans hstep1 hstep2

lemma trial_division_upper (n : ℕ) (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    2 ≤ Nat.sqrt n ∧
    (goodIn 2 (Nat.sqrt n) n).Nonempty ∧
    expectedSteps 2 (Nat.sqrt n) n ≤ Real.sqrt (n : ℝ) / 2 := by
  have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_le_sqrt : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
  have h2_le_sqrt : 2 ≤ Nat.sqrt n := le_trans hp_prime.two_le hp_le_sqrt
  have hp_lt_n : n.minFac < n := by
    have h2p := hp_prime.two_le
    have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ h2p
    have hsq2 : n.minFac * n.minFac ≤ n := by simpa [sq] using hp_sq
    omega
  have hp_good : n.minFac ∈ goodIn 2 (Nat.sqrt n) n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le_sqrt⟩, ?_⟩
    rw [Nat.gcd_eq_left (Nat.minFac_dvd n)]
    exact ⟨hp_prime.one_lt, hp_lt_n⟩
  have hne : (goodIn 2 (Nat.sqrt n) n).Nonempty := ⟨n.minFac, hp_good⟩
  refine ⟨h2_le_sqrt, hne, ?_⟩
  have hsub : goodIn 2 (Nat.sqrt n) n ⊆ Finset.Icc 2 (Nat.sqrt n) := Finset.filter_subset _ _
  have hexp := expectedWaitingTime_eq (Finset.Icc 2 (Nat.sqrt n)) (goodIn 2 (Nat.sqrt n) n) hsub hne
  unfold expectedSteps
  rw [hexp]
  have hN1 : ((Finset.Icc 2 (Nat.sqrt n)).card : ℝ) + 1 = (Nat.sqrt n : ℝ) := by
    have hnat : (Finset.Icc 2 (Nat.sqrt n)).card + 1 = Nat.sqrt n := by
      simp only [Nat.card_Icc]
      omega
    exact_mod_cast hnat
  have hd1 : (2 : ℝ) ≤ ((goodIn 2 (Nat.sqrt n) n).card : ℝ) + 1 := by
    have h1 : 1 ≤ (goodIn 2 (Nat.sqrt n) n).card := Finset.Nonempty.card_pos hne
    have h1r : (1 : ℝ) ≤ ((goodIn 2 (Nat.sqrt n) n).card : ℝ) := by exact_mod_cast h1
    linarith
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have := Nat.sqrt_le n
      exact_mod_cast (by simpa [sq] using this : Nat.sqrt n ^ 2 ≤ n)
    calc (Nat.sqrt n : ℝ)
        = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  rw [hN1]
  calc (Nat.sqrt n : ℝ) / (((goodIn 2 (Nat.sqrt n) n).card : ℝ) + 1)
      ≤ (Nat.sqrt n : ℝ) / 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hd1
    _ ≤ Real.sqrt (n : ℝ) / 2 := by linarith

lemma full_period_distinct_lt_sqrt (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    expectedSteps 1 (p * q) (p * q) < Real.sqrt ((p * q : ℕ) : ℝ) := by
  have hgood_card : (goodIn 1 (p * q) (p * q)).card + 2 = p + q := by
    have htot := goodIn_full_totient (p * q) (by
      have := hp.two_le; have := hq.two_le; nlinarith)
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hphi : Nat.totient (p * q) = (p - 1) * (q - 1) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
    rw [hphi] at htot
    have hp1 : 1 ≤ p := hp.one_le
    have hq1 : 1 ≤ q := hq.one_le
    zify [hp1, hq1] at htot ⊢
    nlinarith
  have hne : (goodIn 1 (p * q) (p * q)).Nonempty := by
    apply Finset.card_pos.mp
    have := hp.two_le
    have := hq.two_le
    omega
  have hsub : goodIn 1 (p * q) (p * q) ⊆ Finset.Icc 1 (p * q) := Finset.filter_subset _ _
  unfold expectedSteps
  rw [expectedWaitingTime_eq _ _ hsub hne]
  have hI : (Finset.Icc 1 (p * q)).card = p * q := by simp
  rw [hI]
  have hd1 : ((goodIn 1 (p * q) (p * q)).card : ℝ) + 1 = (p : ℝ) + (q : ℝ) - 1 := by
    have hnat : (goodIn 1 (p * q) (p * q)).card + 2 = p + q := hgood_card
    have hreal : ((goodIn 1 (p * q) (p * q)).card : ℝ) + 2 = (p : ℝ) + (q : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hd1]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hpq_ge6 : (6 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
    have hnat : 6 ≤ p * q := by
      have := hp.two_le; have := hq.two_le
      rcases lt_or_gt_of_ne hpq with h | h <;> nlinarith
    exact_mod_cast hnat
  have hden_pos : 0 < (p : ℝ) + (q : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hden_pos]
  set s : ℝ := Real.sqrt ((p * q : ℕ) : ℝ)
  have hs_sq : s ^ 2 = ((p * q : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hs_gt2 : 2 < s := by
    have h4 : (2 : ℝ) ^ 2 < ((p * q : ℕ) : ℝ) := by linarith
    have : 2 < Real.sqrt ((p * q : ℕ) : ℝ) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) h4
    exact this
  have hamgm : 2 * s ≤ (p : ℝ) + (q : ℝ) := by
    have hsq_nn : 0 ≤ (Real.sqrt (p : ℝ) - Real.sqrt (q : ℝ)) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) = s := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      rfl
    have hp_sq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ))
    have hq_sq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (q : ℝ))
    nlinarith
  nlinarith

lemma full_period_composite_upper (n : ℕ) (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    (goodIn 1 n n).Nonempty ∧
    expectedSteps 1 n n ≤ Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) := by
  set p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
  have hm_ge_p : p ≤ m := by
    have hpp : p * p ≤ p * m := by rw [hpm]; simpa [sq] using hp_sq
    exact Nat.le_of_mul_le_mul_left hpp hp_prime.pos
  have hm2 : 2 ≤ m := le_trans hp_prime.two_le hm_ge_p
  have hgood_ge : m - 1 ≤ (goodIn 1 n n).card := by
    let img := (Finset.Icc 1 (m - 1)).image (fun j => j * p)
    have hsub : img ⊆ goodIn 1 n n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      have hkp : p ∣ j * p := dvd_mul_left p j
      have hk_pos : 1 ≤ j * p := by
        have := hp_prime.two_le; nlinarith
      have hk_lt : j * p < n := by
        have hlt : j < m := by omega
        have := Nat.mul_lt_mul_of_pos_right hlt hp_prime.pos
        rw [Nat.mul_comm m p, hpm] at this
        exact this
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, le_of_lt hk_lt⟩, ?_, ?_⟩
      · have hdvd : p ∣ Nat.gcd (j * p) n := Nat.dvd_gcd hkp hp_dvd
        have hg_pos : 0 < Nat.gcd (j * p) n := Nat.gcd_pos_of_pos_left n (by omega)
        have hle := Nat.le_of_dvd hg_pos hdvd
        have := hp_prime.two_le
        omega
      · exact lt_of_le_of_lt (Nat.gcd_le_left n (by omega)) hk_lt
    have hinj : Function.Injective (fun j => j * p) := fun a b h =>
      Nat.eq_of_mul_eq_mul_right hp_prime.pos h
    have hcard_img : img.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
      omega
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  have hne : (goodIn 1 n n).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hne, ?_⟩
  have hsub : goodIn 1 n n ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  unfold expectedSteps
  rw [expectedWaitingTime_eq _ _ hsub hne]
  have hI : (Finset.Icc 1 n).card = n := by simp
  rw [hI]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hm_ge_sqrt : Real.sqrt (n : ℝ) ≤ (m : ℝ) := by
    have hnsq : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hnat : n ≤ m * m := by
        rw [← hpm]
        exact Nat.mul_le_mul_right m hm_ge_p
      have hreal : (n : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith
    calc Real.sqrt (n : ℝ)
        ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt hnsq
      _ = (m : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hd1_ge : Real.sqrt (n : ℝ) ≤ ((goodIn 1 n n).card : ℝ) + 1 := by
    have hnat : m ≤ (goodIn 1 n n).card + 1 := by omega
    have hreal : (m : ℝ) ≤ ((goodIn 1 n n).card : ℝ) + 1 := by exact_mod_cast hnat
    exact le_trans hm_ge_sqrt hreal
  have hrew : ((n : ℝ) + 1) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    field_simp
    linarith
  rw [← hrew]
  exact div_le_div_of_nonneg_left (by positivity) hsqrt_pos hd1_ge

lemma singleton_oracle_urn (n : ℕ) (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    (goodIn n.minFac n.minFac n).Nonempty ∧
    expectedSteps n.minFac n.minFac n = 1 := by
  have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_lt_n : n.minFac < n := by
    have h2p := hp_prime.two_le
    have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ h2p
    have hsq2 : n.minFac * n.minFac ≤ n := by simpa [sq] using hp_sq
    omega
  have hp_good : n.minFac ∈ goodIn n.minFac n.minFac n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [Nat.gcd_eq_left (Nat.minFac_dvd n)]
    exact ⟨hp_prime.one_lt, hp_lt_n⟩
  have hne : (goodIn n.minFac n.minFac n).Nonempty := ⟨n.minFac, hp_good⟩
  refine ⟨hne, ?_⟩
  have hsub : goodIn n.minFac n.minFac n ⊆ Finset.Icc n.minFac n.minFac := Finset.filter_subset _ _
  have hI : Finset.Icc n.minFac n.minFac = {n.minFac} := by simp
  have heq : goodIn n.minFac n.minFac n = {n.minFac} := by
    refine Finset.Subset.antisymm ?_ ?_
    · rw [← hI]; exact hsub
    · exact Finset.singleton_subset_iff.mpr hp_good
  unfold expectedSteps
  rw [expectedWaitingTime_eq _ _ hsub hne, hI, heq]
  norm_num

theorem sol_aux : type_of% @OMA.S_mo_334475_c3.main := by
  refine ⟨expectedWaitingTime_eq, goodIn_full_totient, goodIn_le_primeFactors,
    goodIn_distinct_bounds, goodIn_sq_bounds, expectedSteps_semiprime_lower,
    impossibility_of_little_o_sqrt, tendsto_log_rpow_div_sqrt, tendsto_subexp_div_sqrt,
    trial_division_upper, full_period_distinct_lt_sqrt, full_period_composite_upper,
    singleton_oracle_urn⟩

end OMA.P_mo_334475_c3

theorem OMA.solution : type_of% @OMA.S_mo_334475_c3.main := OMA.P_mo_334475_c3.sol_aux
