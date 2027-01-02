import OMAStatements.S_oeis_a326397_c3

/-!
Proof of `OMA.S_oeis_a326397_c3.main` (OEIS A326397).

Definitions `kept`, `entry`, and `mean` come from `oeis-a326397-c2` (reused in
`oeis-a326397-c3`).
- Part 1 (row mean and limit) follows by linearity of expectation after showing that
  reversal `Fin.revPerm.trans` acts freely on permutations for `n ≥ 3` while preserving
  `kept`, and that every ordered pair `(a, b)` with `a ≠ b` appears equally often as
  `(p i, p (finRotate n i))`.
- Part 2 (`T(n, n - 3) = Q(n - 3)` for `n > 4`) identifies `Fin n = ZMod n`, marks one
  of the 3 non-maintained steps (breaks), normalizes it to `-1` and `q 0 = 0` (yielding
  a factor `n^2 / 3`), and classifies the remaining permutations by the lengths
  `(L1, L2, L3)` of the three constant-step blocks.
-/

namespace OMA.P_oeis_a326397_c3

open Filter Topology OMA.S_oeis_a326397_c3

/-! ### Basic properties of `finRotate`, `Fin.revPerm`, `kept`, and `entry` -/

lemma finRotate_val_eq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [finRotate_apply]
    by_cases h : i.val + 1 < m + 1
    · have hlt : i.val < m := by omega
      have hne : i ≠ Fin.last m := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_last] at this
        omega
      have : (i + 1 : Fin (m + 1)).val = (i.val + 1) % (m + 1) := by
        rw [Fin.val_add_one]
        split_ifs with hlast
        · exact absurd hlast hne
        · symm; exact Nat.mod_eq_of_lt h
      exact this
    · have hlast : i = Fin.last m := by
        ext; simp only [Fin.val_last]; omega
      subst hlast
      rw [Fin.val_add_one]
      simp

lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq (by omega)] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma finRotate_sq_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq (by omega), finRotate_val_eq (by omega)] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 2 < n
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · have : i.val + 1 + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  · have h1' : i.val + 1 = n := by omega
    rw [h1', Nat.mod_self] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

lemma finRotate_revPerm_finRotate {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    finRotate n (Fin.revPerm (finRotate n i)) = Fin.revPerm i := by
  ext
  rw [finRotate_val_eq hn]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [finRotate_val_eq hn]
  have hi := i.isLt
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have hlt2 : n - (i.val + 1 + 1) + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have : n - (0 + 1) + 1 = n := by omega
    rw [this, Nat.mod_self]
    omega

lemma kept_revPerm_trans {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    kept (Fin.revPerm.trans p) = kept p := by
  unfold kept
  refine Finset.card_bij (fun i _ => Fin.revPerm (finRotate n i)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi' := hi.2
    simp only [Equiv.trans_apply] at hi'
    rw [finRotate_revPerm_finRotate hn]
    exact hi'.symm
  · intro i _ j _ hij
    have h1 := Fin.revPerm.injective hij
    exact (finRotate n).injective h1
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(finRotate n).symm (Fin.revPerm j), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.trans_apply]
      have h1 : finRotate n ((finRotate n).symm (Fin.revPerm j)) = Fin.revPerm j :=
        Equiv.apply_symm_apply _ _
      have h2 : (finRotate n).symm (Fin.revPerm j) = Fin.revPerm (finRotate n j) := by
        apply (finRotate n).injective
        rw [h1, finRotate_revPerm_finRotate hn]
      rw [h1, h2]
      simp only [Fin.revPerm_apply, Fin.rev_rev]
      exact hj.2.symm
    · simp only [Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.rev_rev]

lemma revPerm_trans_ne_self {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) :
    Fin.revPerm.trans p ≠ p := by
  intro h
  have h0 := congrArg (fun f => f ⟨0, by omega⟩) h
  simp only [Equiv.trans_apply, Fin.revPerm_apply] at h0
  have hinj := p.injective h0
  have hv := congrArg Fin.val hinj
  simp only [Fin.val_rev] at hv
  omega

lemma revPerm_trans_involutive {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Fin.revPerm.trans (Fin.revPerm.trans p) = p := by
  ext i
  simp [Equiv.trans_apply]

lemma two_mul_entry {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    2 * entry n k = (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)).card := by
  classical
  unfold entry
  set S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)
  set f : Equiv.Perm (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun p => ({p, Fin.revPerm.trans p} : Finset (Equiv.Perm (Fin n)))
  have hfib : ∀ s ∈ S.image f, (S.filter (fun p => f p = s)).card = 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p₀, hp₀, rfl⟩
    have hset : S.filter (fun p => f p = f p₀) = {p₀, Fin.revPerm.trans p₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hfq⟩
        have hqmem : q ∈ f q := by simp [f]
        rw [hfq] at hqmem
        simpa [f] using hqmem
      · intro hq
        rcases hq with rfl | rfl
        · exact ⟨hp₀, rfl⟩
        · refine ⟨?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₀ ⊢
            rw [kept_revPerm_trans (by omega), hp₀]
          · simp only [f, revPerm_trans_involutive]
            ext x
            simp [or_comm]
    rw [hset, Finset.card_pair (revPerm_trans_ne_self hn p₀).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
    (fun x hx => Finset.mem_image_of_mem f hx)
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma kept_le {n : ℕ} (p : Equiv.Perm (Fin n)) : kept p ≤ n := by
  unfold kept
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by simp

/-! ### Part 1: Mean number of maintained pairs and its limit -/

lemma perm_pair_fiber_card_eq {n : ℕ} (i j : Fin n) (_hij : i ≠ j)
    (a b a' b' : Fin n) (hab : a ≠ b) (hab' : a' ≠ b') :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i = a ∧ p j = b)).card =
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i = a' ∧ p j = b')).card := by
  classical
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap a a'
  let σ2 : Equiv.Perm (Fin n) := Equiv.swap (σ1 b) b'
  let σ : Equiv.Perm (Fin n) := σ1.trans σ2
  have hσa : σ a = a' := by
    simp only [σ, Equiv.trans_apply, σ1, σ2, Equiv.swap_apply_left]
    have hne1 : a' ≠ Equiv.swap a a' b := by
      intro h
      have h' : Equiv.swap a a' a = Equiv.swap a a' b := by rw [Equiv.swap_apply_left]; exact h
      exact hab ((Equiv.swap a a').injective h')
    exact Equiv.swap_apply_of_ne_of_ne hne1 hab'
  have hσb : σ b = b' := by
    simp only [σ, Equiv.trans_apply, σ2, Equiv.swap_apply_left]
  refine Finset.card_bij (fun p _ => p.trans σ) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simp only [Equiv.trans_apply, hp.1, hp.2, hσa, hσb, and_self]
  · intro p _ q _ hpq
    apply Equiv.ext
    intro x
    have := congrArg (fun e => e x) hpq
    simp only [Equiv.trans_apply] at this
    exact σ.injective this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q.trans σ.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : σ.symm a' = a := by rw [← hσa]; simp
      have h2 : σ.symm b' = b := by rw [← hσb]; simp
      simp [Equiv.trans_apply, hq.1, hq.2, h1, h2]
    · ext x; simp

lemma sum_kept_formula {n : ℕ} (hn : 3 ≤ n) :
    (n - 1) * (∑ p : Equiv.Perm (Fin n), kept p) = 2 * n * Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := finRotate n i0
  have hij0 : i0 ≠ j0 := (finRotate_ne_self (by omega) i0).symm
  let c : ℕ := (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i0 = i0 ∧ p j0 = j0)).card
  have hfib : ∀ (i : Fin n) (a b : Fin n), a ≠ b →
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i = a ∧ p (finRotate n i) = b)).card = c := by
    intro i a b hab
    have hi : i ≠ finRotate n i := (finRotate_ne_self (by omega) i).symm
    -- First move domain (i, finRotate n i) to (i0, j0) via precomposition
    have hdom : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i = a ∧ p (finRotate n i) = b)).card =
        (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i0 = a ∧ p j0 = b)).card := by
      let τ1 : Equiv.Perm (Fin n) := Equiv.swap i0 i
      let τ2 : Equiv.Perm (Fin n) := Equiv.swap (τ1 j0) (finRotate n i)
      let τ : Equiv.Perm (Fin n) := τ1.trans τ2
      have hτ0 : τ i0 = i := by
        simp only [τ, Equiv.trans_apply, τ1, τ2, Equiv.swap_apply_left]
        have hne1 : i ≠ Equiv.swap i0 i j0 := by
          intro h
          have h' : Equiv.swap i0 i i0 = Equiv.swap i0 i j0 := by rw [Equiv.swap_apply_left]; exact h
          exact hij0 ((Equiv.swap i0 i).injective h')
        exact Equiv.swap_apply_of_ne_of_ne hne1 hi
      have hτ1 : τ j0 = finRotate n i := by
        simp only [τ, Equiv.trans_apply, τ2, Equiv.swap_apply_left]
      refine Finset.card_bij (fun p _ => τ.trans p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simp only [Equiv.trans_apply, hτ0, hτ1, hp.1, hp.2, and_self]
      · intro p _ q _ hpq
        apply Equiv.ext
        intro x
        have := congrArg (fun e => e (τ.symm x)) hpq
        simpa [Equiv.trans_apply] using this
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨τ.symm.trans q, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : τ.symm i = i0 := by rw [← hτ0]; simp
          have h2 : τ.symm (finRotate n i) = j0 := by rw [← hτ1]; simp
          simp only [Equiv.trans_apply, h1, h2, hq.1, hq.2, and_self]
        · ext x; simp
    rw [hdom]
    exact perm_pair_fiber_card_eq i0 j0 hij0 a b i0 j0 hab hij0
  -- Total count of permutations = n * (n - 1) * c
  have htot : Fintype.card (Equiv.Perm (Fin n)) = n * (n - 1) * c := by
    let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun ab => ab.1 ≠ ab.2)
    have hcard_pairs : pairs.card = n * (n - 1) := by
      have h1 : pairs = Finset.univ.offDiag := by
        ext ⟨a, b⟩; simp [pairs, Finset.mem_offDiag]
      rw [h1, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have : n * n - n = n * (n - 1) := by
        cases n with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      exact this
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Equiv.Perm (Fin n) => (p i0, p j0))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := pairs)
      (fun p _ => by
        simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hij0 (p.injective h))
    rw [Finset.card_univ] at hpart
    rw [hpart]
    have hsum : ∑ ab ∈ pairs, (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => (p i0, p j0) = ab)).card =
        ∑ _ab ∈ pairs, c := by
      refine Finset.sum_congr rfl ?_
      intro ab hab
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have heq : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => (p i0, p j0) = ab)) =
          (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i0 = ab.1 ∧ p (finRotate n i0) = ab.2)) := by
        ext p; simp [Prod.ext_iff, j0]
      rw [heq]
      exact hfib i0 ab.1 ab.2 hab
    rw [hsum, Finset.sum_const, smul_eq_mul, hcard_pairs]
  -- Swap sum for ∑ p, kept p
  have hkept_sum : ∑ p : Equiv.Perm (Fin n), kept p = 2 * n * n * c := by
    have hswap : ∑ p : Equiv.Perm (Fin n), kept p =
        ∑ i : Fin n, (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
          p (finRotate n i) = finRotate n (p i) ∨ p i = finRotate n (p (finRotate n i)))).card := by
      simp only [kept, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have heach : ∀ i : Fin n,
        (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
          p (finRotate n i) = finRotate n (p i) ∨ p i = finRotate n (p (finRotate n i)))).card =
        2 * n * c := by
      intro i
      let adj : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun ab => ab.2 = finRotate n ab.1 ∨ ab.1 = finRotate n ab.2)
      have hadj_card : adj.card = 2 * n := by
        let s1 : Finset (Fin n × Fin n) := Finset.univ.image (fun a => (a, finRotate n a))
        let s2 : Finset (Fin n × Fin n) := Finset.univ.image (fun b => (finRotate n b, b))
        have hu : adj = s1 ∪ s2 := by
          ext ⟨a, b⟩
          simp only [adj, s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro (h | h)
            · left; exact ⟨a, rfl, h.symm⟩
            · right; exact ⟨b, h.symm, rfl⟩
          · rintro (⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
            · left; rfl
            · right; rfl
        have hdisj : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          simp only [s1, s2, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨x, rfl, rfl⟩
          rcases h2 with ⟨y, hy1, hy2⟩
          have : finRotate n (finRotate n y) = y := by rw [hy1, hy2]
          exact finRotate_sq_ne_self hn y this
        have hc1 : s1.card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin]
        have hc2 : s2.card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin]
        rw [hu, Finset.card_union_of_disjoint hdisj, hc1, hc2]; ring
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun p : Equiv.Perm (Fin n) => (p i, p (finRotate n i)))
        (s := Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
          p (finRotate n i) = finRotate n (p i) ∨ p i = finRotate n (p (finRotate n i))))
        (t := adj)
        (fun p hp => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe, adj, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hp)
      rw [hpart]
      have hsum : ∑ ab ∈ adj, ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            p (finRotate n i) = finRotate n (p i) ∨ p i = finRotate n (p (finRotate n i)))).filter
            (fun p => (p i, p (finRotate n i)) = ab)).card = ∑ _ab ∈ adj, c := by
        refine Finset.sum_congr rfl ?_
        intro ab hab
        simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        have hne : ab.1 ≠ ab.2 := by
          rcases hab with h | h
          · rw [h]; exact (finRotate_ne_self (by omega) ab.1).symm
          · rw [h]; exact finRotate_ne_self (by omega) ab.2
        have heq : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            p (finRotate n i) = finRotate n (p i) ∨ p i = finRotate n (p (finRotate n i)))).filter
            (fun p => (p i, p (finRotate n i)) = ab) =
            Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p i = ab.1 ∧ p (finRotate n i) = ab.2) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
          constructor
          · exact fun h => h.2
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h1, h2⟩
            rw [h1, h2]; exact hab
        rw [heq]
        exact hfib i ab.1 ab.2 hne
      rw [hsum, Finset.sum_const, smul_eq_mul, hadj_card]
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hkept_sum, htot]
  ring

lemma mean_formula {n : ℕ} (hn : 3 ≤ n) :
    mean n = 2 + 2 / ((n : ℝ) - 1) := by
  classical
  unfold mean
  have hden_nat : 2 * ∑ k ∈ Finset.range (n + 1), entry n k = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range (n + 1), 2 * entry n k =
        ∑ k ∈ Finset.range (n + 1), (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)).card :=
      Finset.sum_congr rfl (fun k _ => two_mul_entry hn k)
    rw [h1, ← Finset.card_eq_sum_card_fiberwise
      (f := fun p : Equiv.Perm (Fin n) => kept p)
      (s := Finset.univ)
      (t := Finset.range (n + 1))
      (fun p _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (kept_le p)))]
    simp
  have hnum_nat : 2 * ∑ k ∈ Finset.range (n + 1), k * entry n k = ∑ p : Equiv.Perm (Fin n), kept p := by
    rw [Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range (n + 1), 2 * (k * entry n k) =
        ∑ k ∈ Finset.range (n + 1), k * (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)).card := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← two_mul_entry hn k]
      ring
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun p : Equiv.Perm (Fin n) => kept p)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := Finset.range (n + 1))
      (f := fun p : Equiv.Perm (Fin n) => kept p)
      (fun p _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (kept_le p)))
    rw [← hfib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hconst : ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k), kept p =
        ∑ _p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k), k :=
      Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrel : (n - 1) * (∑ k ∈ Finset.range (n + 1), k * entry n k) =
      2 * n * (∑ k ∈ Finset.range (n + 1), entry n k) := by
    have hsk := sum_kept_formula hn
    rw [← hnum_nat, ← hden_nat] at hsk
    have h2mul : 2 * ((n - 1) * ∑ k ∈ Finset.range (n + 1), k * entry n k) =
        2 * (2 * n * ∑ k ∈ Finset.range (n + 1), entry n k) := by
      calc 2 * ((n - 1) * ∑ k ∈ Finset.range (n + 1), k * entry n k)
          = (n - 1) * (2 * ∑ k ∈ Finset.range (n + 1), k * entry n k) := by ring
        _ = 2 * n * (2 * ∑ k ∈ Finset.range (n + 1), entry n k) := hsk
        _ = 2 * (2 * n * ∑ k ∈ Finset.range (n + 1), entry n k) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2mul
  have hden_pos : (0 : ℝ) < ∑ k ∈ Finset.range (n + 1), (entry n k : ℝ) := by
    have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.factorial_pos n
    have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), entry n k := by omega
    exact_mod_cast hsum_pos
  have hden_ne : (∑ k ∈ Finset.range (n + 1), (entry n k : ℝ)) ≠ 0 := ne_of_gt hden_pos
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrelR : ((n : ℝ) - 1) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (entry n k : ℝ)) =
      2 * (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (entry n k : ℝ)) := by
    have hcast : (((n - 1) * ∑ k ∈ Finset.range (n + 1), k * entry n k : ℕ) : ℝ) =
        ((2 * n * ∑ k ∈ Finset.range (n + 1), entry n k : ℕ) : ℝ) := by
      exact_mod_cast hrel
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
    exact hcast
  rw [div_eq_iff hden_ne]
  have h2 : (2 + 2 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) = 2 * (n : ℝ) := by
    field_simp [hn1_ne]
    ring
  apply mul_left_cancel₀ hn1_ne
  calc ((n : ℝ) - 1) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (entry n k : ℝ)
      = 2 * (n : ℝ) * ∑ k ∈ Finset.range (n + 1), (entry n k : ℝ) := hrelR
    _ = ((2 + 2 / ((n : ℝ) - 1)) * ((n : ℝ) - 1)) * ∑ k ∈ Finset.range (n + 1), (entry n k : ℝ) := by
        rw [h2]
    _ = ((n : ℝ) - 1) * ((2 + 2 / ((n : ℝ) - 1)) * ∑ k ∈ Finset.range (n + 1), (entry n k : ℝ)) := by
        ring

lemma mean_tendsto : Tendsto mean atTop (𝓝 2) := by
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) + 2 / ((n : ℝ) - 1)) atTop (𝓝 (2 + 0)) := by
    refine tendsto_const_nhds.add ?_
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (mean_formula hn).symm

/-! ### Part 2: Exact formula for `T(n, n - 3)` for `n > 4` -/

section Part2

variable {m : ℕ}

def finToZMod (i : Fin (m + 1)) : ZMod (m + 1) := i

def zmodToFin (i : ZMod (m + 1)) : Fin (m + 1) := i

lemma finRotate_succ_eq_add_one (i : Fin (m + 1)) :
    finToZMod (finRotate (m + 1) i) = finToZMod i + 1 := by
  apply ZMod.val_injective (m + 1)
  change (finRotate (m + 1) i).val = (finToZMod i + 1).val
  rw [finRotate_val_eq (by omega)]
  have hadd : finToZMod i + 1 = (((finToZMod i).val + 1 : ℕ) : ZMod (m + 1)) := by
    push_cast; simp
  rw [hadd, ZMod.val_natCast]
  rfl

def isBreak (p : Equiv.Perm (ZMod (m + 1))) (i : ZMod (m + 1)) : Prop :=
  p (i + 1) - p i ≠ 1 ∧ p (i + 1) - p i ≠ -1

instance (p : Equiv.Perm (ZMod (m + 1))) (i : ZMod (m + 1)) : Decidable (isBreak p i) := by
  unfold isBreak; infer_instance

def breaks (p : Equiv.Perm (ZMod (m + 1))) : Finset (ZMod (m + 1)) :=
  Finset.univ.filter (fun i => isBreak p i)

lemma kept_add_breaks_card (p : Equiv.Perm (ZMod (m + 1))) :
    kept (p : Equiv.Perm (Fin (m + 1))) + (breaks p).card = m + 1 := by
  classical
  let pFin : Equiv.Perm (Fin (m + 1)) := p
  have hpf : ∀ i : Fin (m + 1), finToZMod (pFin i) = p (finToZMod i) := fun _ => rfl
  have h1 : kept pFin =
      (Finset.univ.filter (fun i : ZMod (m + 1) => ¬ isBreak p i)).card := by
    unfold kept
    refine Finset.card_bij (fun i _ => finToZMod i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [isBreak, not_and_or, not_ne_iff]
      rcases hi.2 with h | h
      · left
        have h' : p (finToZMod i + 1) = p (finToZMod i) + 1 := by
          have := congrArg finToZMod h
          simpa only [hpf, finRotate_succ_eq_add_one] using this
        linear_combination h'
      · right
        have h' : p (finToZMod i) = p (finToZMod i + 1) + 1 := by
          have := congrArg finToZMod h
          simpa only [hpf, finRotate_succ_eq_add_one] using this
        linear_combination -h'
    · intro i _ j _ h; exact h
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨zmodToFin i, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [isBreak, not_and_or, not_ne_iff] at hi
      have hfg : finToZMod (zmodToFin i) = i := rfl
      rcases hi.2 with h | h
      · left
        have h' : p (finToZMod (zmodToFin i) + 1) = p (finToZMod (zmodToFin i)) + 1 := by
          rw [hfg]; linear_combination h
        change finToZMod (pFin (finRotate (m + 1) (zmodToFin i))) =
          finToZMod (finRotate (m + 1) (pFin (zmodToFin i)))
        rw [hpf, finRotate_succ_eq_add_one, finRotate_succ_eq_add_one, hpf]
        exact h'
      · right
        have h' : p (finToZMod (zmodToFin i)) = p (finToZMod (zmodToFin i) + 1) + 1 := by
          rw [hfg]; linear_combination -h
        change finToZMod (pFin (zmodToFin i)) =
          finToZMod (finRotate (m + 1) (pFin (finRotate (m + 1) (zmodToFin i))))
        rw [hpf, finRotate_succ_eq_add_one, hpf, finRotate_succ_eq_add_one]
        exact h'
  change kept pFin + (breaks p).card = m + 1
  rw [h1, breaks, add_comm]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (m + 1))))
    (p := fun i => isBreak p i)
  simpa [ZMod.card] using hcard

lemma kept_eq_sub_three_iff (hm : 4 ≤ m) (p : Equiv.Perm (ZMod (m + 1))) :
    kept p = (m + 1) - 3 ↔ (breaks p).card = 3 := by
  have h := kept_add_breaks_card p
  omega

def S0 (m : ℕ) : Finset (Equiv.Perm (ZMod (m + 1))) :=
  Finset.univ.filter (fun q => q 0 = 0 ∧ (-1 : ZMod (m + 1)) ∈ breaks q ∧ (breaks q).card = 3)

lemma three_mul_card_breaks_eq_three :
    3 * (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => (breaks p).card = 3)).card =
    (m + 1) * (m + 1) * (S0 m).card := by
  classical
  set P3 := Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => (breaks p).card = 3)
  set pairs := (P3 ×ˢ (Finset.univ : Finset (ZMod (m + 1)))).filter (fun pb => pb.2 ∈ breaks pb.1)
  have hleft : pairs.card = 3 * P3.card := by
    have h1 : pairs.card = ∑ p ∈ P3, (breaks p).card := by
      rw [Finset.card_filter]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro p _
      simp
    rw [h1]
    have h2 : ∑ p ∈ P3, (breaks p).card = ∑ _p ∈ P3, 3 :=
      Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hright : pairs.card = (m + 1) * (m + 1) * (S0 m).card := by
    set rhs := ((Finset.univ : Finset (ZMod (m + 1))) ×ˢ (Finset.univ : Finset (ZMod (m + 1)))) ×ˢ S0 m
    have hrhs_card : rhs.card = (m + 1) * (m + 1) * (S0 m).card := by
      simp [rhs, Finset.card_product, ZMod.card]
    rw [← hrhs_card]
    refine Finset.card_bij
      (fun pb _ => ((pb.2, pb.1 (pb.2 + 1)),
        ((Equiv.addRight (pb.2 + 1)).trans pb.1).trans (Equiv.addRight (- pb.1 (pb.2 + 1)))))
      ?_ ?_ ?_
    · intro ⟨p, b⟩ hpb
      simp only [pairs, P3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        and_true] at hpb
      rcases hpb with ⟨hcard, hb⟩
      simp only [rhs, S0, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      set q : Equiv.Perm (ZMod (m + 1)) :=
        ((Equiv.addRight (b + 1)).trans p).trans (Equiv.addRight (- p (b + 1)))
      have hq_apply : ∀ i, q i = p (i + (b + 1)) + (- p (b + 1)) := fun i => rfl
      have hq0 : q 0 = 0 := by simp [hq_apply]
      have hq_break : ∀ i, i ∈ breaks q ↔ i + (b + 1) ∈ breaks p := by
        intro i
        rw [breaks, breaks, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, isBreak, hq_apply]
        have hsub : (p (i + 1 + (b + 1)) + -p (b + 1)) - (p (i + (b + 1)) + -p (b + 1)) =
            p (i + (b + 1) + 1) - p (i + (b + 1)) := by ring_nf
        rw [hsub]
      refine ⟨hq0, ?_, ?_⟩
      · rw [hq_break]
        convert hb using 1
        ring
      · have hbij : (breaks q).card = (breaks p).card := by
          refine Finset.card_bij (fun i _ => i + (b + 1)) ?_ ?_ ?_
          · intro i hi; exact (hq_break i).mp hi
          · intro i _ j _ h; exact add_right_cancel h
          · intro j hj
            refine ⟨j - (b + 1), ?_, sub_add_cancel j (b + 1)⟩
            rw [hq_break, sub_add_cancel]; exact hj
        rw [hbij, hcard]
    · intro ⟨p1, b1⟩ _ ⟨p2, b2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hb, hc⟩, hq⟩
      subst hb
      ext
      · rename_i x
        have hx := congrArg (fun e : Equiv.Perm (ZMod (m + 1)) => e (x - (b1 + 1))) hq
        simp only [Equiv.trans_apply, Equiv.coe_addRight, sub_add_cancel] at hx
        rw [hc] at hx
        exact add_right_cancel hx
      · rfl
    · intro ⟨⟨b, c⟩, q⟩ hbcq
      simp only [rhs, S0, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hbcq
      rcases hbcq with ⟨hq0, hbm1, hqcard⟩
      let p : Equiv.Perm (ZMod (m + 1)) :=
        ((Equiv.addRight (-(b + 1))).trans q).trans (Equiv.addRight c)
      have hp_apply : ∀ j, p j = q (j + -(b + 1)) + c := fun j => rfl
      have hp_break : ∀ j, j ∈ breaks p ↔ j + -(b + 1) ∈ breaks q := by
        intro j
        rw [breaks, breaks, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, isBreak, hp_apply]
        have hsub : (q (j + 1 + -(b + 1)) + c) - (q (j + -(b + 1)) + c) =
            q (j + -(b + 1) + 1) - q (j + -(b + 1)) := by ring_nf
        rw [hsub]
      refine ⟨(p, b), ?_, ?_⟩
      · simp only [pairs, P3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          and_true]
        refine ⟨?_, ?_⟩
        · have hbij : (breaks p).card = (breaks q).card := by
            refine Finset.card_bij (fun j _ => j + -(b + 1)) ?_ ?_ ?_
            · intro j hj; exact (hp_break j).mp hj
            · intro j _ k _ h; exact add_right_cancel h
            · intro i hi
              refine ⟨i + (b + 1), ?_, by ring⟩
              rw [hp_break]; convert hi using 1; ring
          rw [hbij, hqcard]
        · rw [hp_break]
          convert hbm1 using 1
          ring
      · simp only [Prod.mk.injEq]
        refine ⟨⟨trivial, ?_⟩, ?_⟩
        · simp [hp_apply, hq0]
        · ext x
          simp only [Equiv.trans_apply, Equiv.coe_addRight, hp_apply]
          ring_nf
          rw [hq0, sub_zero]
  rw [← hleft, hright]

/-! ### Helper arithmetic in `ZMod (m + 1)` -/

lemma zmod_cast_eq_iff (_hm : 4 ≤ m) (a b : ℕ) (ha : a < m + 1) (hb : b < m + 1) :
    (a : ZMod (m + 1)) = (b : ZMod (m + 1)) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    exact hv
  · intro h; rw [h]

lemma zmod_val_add_of_lt (a b : ℕ) (h : a + b < m + 1) :
    ((a : ZMod (m + 1)) + (b : ZMod (m + 1))).val = a + b := by
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt h]

lemma zmod_ne_one_and_neg_one_of_nat (a : ℕ) (h1 : 2 ≤ a) (h2 : a ≤ m - 1) :
    (a : ZMod (m + 1)) ≠ 1 ∧ (a : ZMod (m + 1)) ≠ -1 := by
  have hm1 : 1 < m + 1 := by omega
  have hlt : a < m + 1 := by omega
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one'' (by omega)] at hv
    omega
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_neg_one] at hv
    omega

lemma zmod_neg_ne_one_and_neg_one_of_nat (a : ℕ) (h1 : 2 ≤ a) (h2 : a ≤ m - 1) :
    -(a : ZMod (m + 1)) ≠ 1 ∧ -(a : ZMod (m + 1)) ≠ -1 := by
  have h := zmod_ne_one_and_neg_one_of_nat a h1 h2
  constructor
  · intro heq
    apply h.2
    linear_combination -heq
  · intro heq
    apply h.1
    linear_combination -heq

lemma zmod_one_ne_neg_one (hm : 4 ≤ m) : (1 : ZMod (m + 1)) ≠ -1 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_neg_one] at hv
  omega

lemma zmod_two_ne_zero (hm : 4 ≤ m) : (2 : ZMod (m + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod (m + 1)) = ((2 : ℕ) : ZMod (m + 1)) := by norm_num
  rw [h2, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

/-! ### Block-linearity and interval-partition lemmas -/

lemma block_linear (hm : 4 ≤ m) (q : Equiv.Perm (ZMod (m + 1)))
    (a L : ℕ) (hL : 1 ≤ L) (_haL : a + L ≤ m + 1)
    (hno : ∀ j : ℕ, j + 1 < L → ¬ isBreak q ((a + j : ℕ) : ZMod (m + 1))) :
    ∃ s : ZMod (m + 1), (s = 1 ∨ s = -1) ∧
      ∀ j : ℕ, j < L → q ((a + j : ℕ) : ZMod (m + 1)) = q ((a : ℕ) : ZMod (m + 1)) + s * (j : ZMod (m + 1)) := by
  by_cases hL1 : L = 1
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  · have hL2 : 2 ≤ L := by omega
    have h0 := hno 0 (by omega)
    simp only [isBreak, not_and_or, not_ne_iff, add_zero] at h0
    set s : ZMod (m + 1) := q ((a : ℕ) + 1) - q (a : ℕ)
    have hs : s = 1 ∨ s = -1 := h0
    refine ⟨s, hs, ?_⟩
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      rcases j with _ | k
      · simp
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [zero_add, Nat.cast_add, Nat.cast_one, mul_one, s]
          ring
        · have ihk := ih k (by omega) (by omega)
          have ihprev := ih (k - 1) (by omega) (by omega)
          have hstep := hno k (by omega)
          simp only [isBreak, not_and_or, not_ne_iff] at hstep
          have hstep' : q ((a + (k + 1) : ℕ) : ZMod (m + 1)) - q ((a + k : ℕ) : ZMod (m + 1)) = 1 ∨
              q ((a + (k + 1) : ℕ) : ZMod (m + 1)) - q ((a + k : ℕ) : ZMod (m + 1)) = -1 := by
            have harg : ((a + k : ℕ) : ZMod (m + 1)) + 1 = ((a + (k + 1) : ℕ) : ZMod (m + 1)) := by
              push_cast; ring
            rwa [harg] at hstep
          have hsame : q ((a + (k + 1) : ℕ) : ZMod (m + 1)) - q ((a + k : ℕ) : ZMod (m + 1)) = s := by
            rcases hs with hs1 | hs2 <;> rcases hstep' with ht1 | ht2
            · rw [ht1, hs1]
            · exfalso
              have heq : q ((a + (k + 1) : ℕ) : ZMod (m + 1)) = q ((a + (k - 1) : ℕ) : ZMod (m + 1)) := by
                rw [ihprev]
                have hk1 : ((k - 1 : ℕ) : ZMod (m + 1)) = (k : ZMod (m + 1)) - 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hk1, hs1]
                rw [hs1] at ihk
                linear_combination ht2 + ihk
              have hinj := q.injective heq
              have h2 : (2 : ZMod (m + 1)) = 0 := by
                have hcast : ((a + (k + 1) : ℕ) : ZMod (m + 1)) - ((a + (k - 1) : ℕ) : ZMod (m + 1)) = 2 := by
                  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
                  ring
                rw [← hcast, hinj, sub_self]
              exact zmod_two_ne_zero hm h2
            · exfalso
              have heq : q ((a + (k + 1) : ℕ) : ZMod (m + 1)) = q ((a + (k - 1) : ℕ) : ZMod (m + 1)) := by
                rw [ihprev]
                have hk1 : ((k - 1 : ℕ) : ZMod (m + 1)) = (k : ZMod (m + 1)) - 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hk1, hs2]
                rw [hs2] at ihk
                linear_combination ht1 + ihk
              have hinj := q.injective heq
              have h2 : (2 : ZMod (m + 1)) = 0 := by
                have hcast : ((a + (k + 1) : ℕ) : ZMod (m + 1)) - ((a + (k - 1) : ℕ) : ZMod (m + 1)) = 2 := by
                  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
                  ring
                rw [← hcast, hinj, sub_self]
              exact zmod_two_ne_zero hm h2
            · rw [ht2, hs2]
          have hcast_k1 : ((k + 1 : ℕ) : ZMod (m + 1)) = (k : ZMod (m + 1)) + 1 := by
            push_cast; rfl
          rw [hcast_k1]
          linear_combination hsame + ihk

lemma arc_disjoint_from_prefix {L1 L : ℕ} (hL1 : 1 ≤ L1) (hL : 1 ≤ L) (_hsum : L1 + L ≤ m + 1)
    (a : ℕ) (ha : a < m + 1)
    (hdisj : ∀ j : ℕ, j < L → ∀ i : ℕ, i < L1 → ((a + j : ℕ) : ZMod (m + 1)) ≠ (i : ZMod (m + 1))) :
    L1 ≤ a ∧ a + L ≤ m + 1 := by
  constructor
  · by_contra hlt
    push Not at hlt
    exact hdisj 0 (by omega) a hlt (by simp)
  · by_contra hgt
    push Not at hgt
    have hj : m + 1 - a < L := by omega
    have h0 := hdisj (m + 1 - a) hj 0 (by omega)
    have hcast : ((a + (m + 1 - a) : ℕ) : ZMod (m + 1)) = 0 := by
      have : a + (m + 1 - a) = m + 1 := by omega
      rw [this, ZMod.natCast_self]
    exact h0 (by simpa using hcast)

/-! ### Explicit block-permutation constructor -/

def mkBlockFun (L1 L2 a2 a3 : ℕ) (rev2 rev3 : Bool) (i : ZMod (m + 1)) : ZMod (m + 1) :=
  let v := i.val
  if v < L1 then (v : ZMod (m + 1))
  else if v < L1 + L2 then
    if rev2 then ((a2 + L2 - 1 - (v - L1) : ℕ) : ZMod (m + 1))
    else ((a2 + (v - L1) : ℕ) : ZMod (m + 1))
  else
    if rev3 then ((a3 + (m + 1 - L1 - L2) - 1 - (v - (L1 + L2)) : ℕ) : ZMod (m + 1))
    else ((a3 + (v - (L1 + L2)) : ℕ) : ZMod (m + 1))

lemma mkBlockFun_injective {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) :
    Function.Injective (mkBlockFun (m := m) L1 L2 a2 a3 rev2 rev3) := by
  intro i j hij
  set L3 := m + 1 - L1 - L2
  have hL3 : 1 ≤ L3 := by omega
  have ha2_lo : L1 ≤ a2 := by rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have ha2_hi : a2 + L2 ≤ m + 1 := by rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have ha3_lo : L1 ≤ a3 := by rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have ha3_hi : a3 + L3 ≤ m + 1 := by rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hdisj23 : a2 + L2 ≤ a3 ∨ a3 + L3 ≤ a2 := by
    rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hval : ∀ x : ZMod (m + 1), (mkBlockFun (m := m) L1 L2 a2 a3 rev2 rev3 x).val =
      if x.val < L1 then x.val
      else if x.val < L1 + L2 then
        if rev2 then a2 + L2 - 1 - (x.val - L1) else a2 + (x.val - L1)
      else
        if rev3 then a3 + L3 - 1 - (x.val - (L1 + L2)) else a3 + (x.val - (L1 + L2)) := by
    intro x
    have hx : x.val < m + 1 := ZMod.val_lt x
    unfold mkBlockFun
    dsimp only
    split_ifs <;> rw [ZMod.val_natCast_of_lt (by omega)]
  have hv := congrArg ZMod.val hij
  rw [hval i, hval j] at hv
  have hi : i.val < m + 1 := ZMod.val_lt i
  have hj : j.val < m + 1 := ZMod.val_lt j
  apply ZMod.val_injective (m + 1)
  split_ifs at hv <;> omega

noncomputable def mkBlockPerm {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) :
    Equiv.Perm (ZMod (m + 1)) :=
  Equiv.ofBijective (mkBlockFun (m := m) L1 L2 a2 a3 rev2 rev3)
    (Finite.injective_iff_bijective.mp (mkBlockFun_injective rev2 rev3 hL1 hL2 hL12 hpart))

lemma mkBlockPerm_apply {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1))
    (i : ZMod (m + 1)) :
    mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart i = mkBlockFun L1 L2 a2 a3 rev2 rev3 i := rfl

lemma mkBlockPerm_zero {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) :
    mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart 0 = 0 := by
  simp [mkBlockPerm_apply, mkBlockFun, show 0 < L1 by omega]

lemma mkBlockPerm_breaks_subset {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) :
    breaks (mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart) ⊆
      {((L1 - 1 : ℕ) : ZMod (m + 1)), ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))} := by
  intro i hi
  rw [breaks, Finset.mem_filter] at hi
  have hbrk : isBreak (mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart) i := hi.2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hlt : i.val < m + 1 := ZMod.val_lt i
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne1, hne2, hne3⟩
  have hv1 : i.val ≠ L1 - 1 := by
    intro h; apply hne1; apply ZMod.val_injective (m + 1)
    rw [ZMod.val_natCast_of_lt (by omega)]; exact h
  have hv2 : i.val ≠ L1 + L2 - 1 := by
    intro h; apply hne2; apply ZMod.val_injective (m + 1)
    rw [ZMod.val_natCast_of_lt (by omega)]; exact h
  have hv3 : i.val ≠ m := by
    intro h; apply hne3; apply ZMod.val_injective (m + 1)
    rw [ZMod.val_neg_one]; exact h
  have hi1_val : (i + 1 : ZMod (m + 1)).val = i.val + 1 := by
    have : (i + 1 : ZMod (m + 1)) = ((i.val + 1 : ℕ) : ZMod (m + 1)) := by
      push_cast; simp
    rw [this, ZMod.val_natCast_of_lt (by omega)]
  have hdiff : mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart (i + 1) -
      mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart i = 1 ∨
      mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart (i + 1) -
      mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart i = -1 := by
    simp only [mkBlockPerm_apply, mkBlockFun, hi1_val]
    by_cases hc1 : i.val < L1
    · have hc1' : i.val + 1 < L1 := by omega
      simp only [hc1, hc1', ↓reduceIte]
      left; push_cast; ring
    · by_cases hc2 : i.val < L1 + L2
      · have hc2' : i.val + 1 < L1 + L2 := by omega
        have hc1' : ¬ (i.val + 1 < L1) := by omega
        simp only [hc1, hc1', hc2, hc2', ↓reduceIte]
        cases rev2
        · left
          simp only [Bool.false_eq_true, ↓reduceIte]
          have : a2 + (i.val + 1 - L1) = a2 + (i.val - L1) + 1 := by omega
          rw [this]; push_cast; ring
        · right
          simp only [↓reduceIte]
          have : a2 + L2 - 1 - (i.val - L1) = a2 + L2 - 1 - (i.val + 1 - L1) + 1 := by omega
          rw [this]; push_cast; ring
      · have hc1' : ¬ (i.val + 1 < L1) := by omega
        have hc2' : ¬ (i.val + 1 < L1 + L2) := by omega
        simp only [hc1, hc1', hc2, hc2', ↓reduceIte]
        cases rev3
        · left
          simp only [Bool.false_eq_true, ↓reduceIte]
          have : a3 + (i.val + 1 - (L1 + L2)) = a3 + (i.val - (L1 + L2)) + 1 := by omega
          rw [this]; push_cast; ring
        · right
          simp only [↓reduceIte]
          have : a3 + (m + 1 - L1 - L2) - 1 - (i.val - (L1 + L2)) =
              a3 + (m + 1 - L1 - L2) - 1 - (i.val + 1 - (L1 + L2)) + 1 := by omega
          rw [this]; push_cast; ring
  rcases hdiff with h | h
  · exact hbrk.1 h
  · exact hbrk.2 h

lemma breaks_triple_card {L1 L2 : ℕ} (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1) :
    ({((L1 - 1 : ℕ) : ZMod (m + 1)), ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))} :
      Finset (ZMod (m + 1))).card = 3 := by
  have h12 : ((L1 - 1 : ℕ) : ZMod (m + 1)) ≠ ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have h13 : ((L1 - 1 : ℕ) : ZMod (m + 1)) ≠ (-1 : ZMod (m + 1)) := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one] at hv; omega
  have h23 : ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) ≠ (-1 : ZMod (m + 1)) := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one] at hv; omega
  simp [Finset.card_insert_of_notMem, h12, h13, h23]

def negPerm (q : Equiv.Perm (ZMod (m + 1))) : Equiv.Perm (ZMod (m + 1)) :=
  q.trans (Equiv.neg (ZMod (m + 1)))

lemma negPerm_apply (q : Equiv.Perm (ZMod (m + 1))) (i : ZMod (m + 1)) :
    negPerm q i = - q i := rfl

lemma negPerm_involutive (q : Equiv.Perm (ZMod (m + 1))) :
    negPerm (negPerm q) = q := by
  ext i; simp [negPerm_apply]

lemma breaks_negPerm (q : Equiv.Perm (ZMod (m + 1))) :
    breaks (negPerm q) = breaks q := by
  ext i
  rw [breaks, breaks, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, isBreak, negPerm_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h; apply h2; linear_combination -h
    · intro h; apply h1; linear_combination -h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h; apply h2; linear_combination -h
    · intro h; apply h1; linear_combination -h

lemma negPerm_zero (q : Equiv.Perm (ZMod (m + 1))) (hq0 : q 0 = 0) :
    negPerm q 0 = 0 := by
  simp [negPerm_apply, hq0]

/-! ### Fibers of `S0` indexed by `(L1, L2)` -/

def fiber (m L1 L2 : ℕ) : Finset (Equiv.Perm (ZMod (m + 1))) :=
  (S0 m).filter (fun q => breaks q =
    {((L1 - 1 : ℕ) : ZMod (m + 1)), ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))})

lemma mkBlockPerm_mem_fiber_iff {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) :
    mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart ∈ fiber m L1 L2 ↔
      isBreak (mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart) ((L1 - 1 : ℕ) : ZMod (m + 1)) ∧
      isBreak (mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart) ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) ∧
      isBreak (mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart) (-1 : ZMod (m + 1)) := by
  set q := mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart
  set T : Finset (ZMod (m + 1)) :=
    {((L1 - 1 : ℕ) : ZMod (m + 1)), ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))}
  constructor
  · intro hmem
    simp only [fiber, Finset.mem_filter] at hmem
    have hbr := hmem.2
    have hm1 : ((L1 - 1 : ℕ) : ZMod (m + 1)) ∈ breaks q := by rw [hbr]; simp
    have hm2 : ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) ∈ breaks q := by rw [hbr]; simp
    have hm3 : (-1 : ZMod (m + 1)) ∈ breaks q := by rw [hbr]; simp
    simp only [breaks, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2 hm3
    exact ⟨hm1, hm2, hm3⟩
  · rintro ⟨hb1, hb2, hb3⟩
    have hsub : breaks q ⊆ T := mkBlockPerm_breaks_subset rev2 rev3 hL1 hL2 hL12 hpart
    have hsup : T ⊆ breaks q := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [breaks, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · exact hb1
      · exact hb2
      · exact hb3
    have heq : breaks q = T := Finset.Subset.antisymm hsub hsup
    simp only [fiber, S0, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨mkBlockPerm_zero rev2 rev3 hL1 hL2 hL12 hpart, ?_, ?_⟩, heq⟩
    · rw [heq]; simp [T]
    · rw [heq]; exact breaks_triple_card hL1 hL2 hL12

lemma mkBlockPerm_eval_nat {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1))
    (k : ℕ) (hk : k < m + 1) :
    mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart (k : ZMod (m + 1)) =
      if k < L1 then (k : ZMod (m + 1))
      else if k < L1 + L2 then
        if rev2 then ((a2 + L2 - 1 - (k - L1) : ℕ) : ZMod (m + 1))
        else ((a2 + (k - L1) : ℕ) : ZMod (m + 1))
      else
        if rev3 then ((a3 + (m + 1 - L1 - L2) - 1 - (k - (L1 + L2)) : ℕ) : ZMod (m + 1))
        else ((a3 + (k - (L1 + L2)) : ℕ) : ZMod (m + 1)) := by
  simp only [mkBlockPerm_apply, mkBlockFun, ZMod.val_natCast_of_lt hk]

/-! ### Exact classification of `q ∈ fiber m L1 L2` with `L1 = 1 ∨ q 1 = 1` -/

lemma fiber_pos_eq_mkBlockPerm (hm : 4 ≤ m) {L1 L2 : ℕ}
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (q : Equiv.Perm (ZMod (m + 1))) (hq : q ∈ fiber m L1 L2)
    (hpos : L1 = 1 ∨ q 1 = 1) :
    ∃ (a2 a3 : ℕ) (rev2 rev3 : Bool)
      (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)),
      q = mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart := by
  set L3 := m + 1 - L1 - L2
  have hL3 : 1 ≤ L3 := by omega
  simp only [fiber, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨⟨hq0, _, _⟩, hbr⟩
  have hno_break : ∀ k : ℕ, k < m + 1 → k ≠ L1 - 1 → k ≠ L1 + L2 - 1 → k ≠ m →
      ¬ isBreak q (k : ZMod (m + 1)) := by
    intro k hk h1 h2 h3 hbrk
    have hmem : (k : ZMod (m + 1)) ∈ breaks q := by
      simp [breaks, hbrk]
    rw [hbr] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with heq | heq | heq
    · have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt (by omega)] at hv; exact h1 hv
    · have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt (by omega)] at hv; exact h2 hv
    · have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hk, ZMod.val_neg_one] at hv; exact h3 hv
  -- Block 1: q(j) = j for j < L1
  have hB1 : ∀ j : ℕ, j < L1 → q (j : ZMod (m + 1)) = (j : ZMod (m + 1)) := by
    obtain ⟨s1, hs1, hlin1⟩ := block_linear hm q 0 L1 hL1 (by omega)
      (fun j hj => by simpa using hno_break j (by omega) (by omega) (by omega) (by omega))
    intro j hj
    have h := hlin1 j hj
    simp only [zero_add, Nat.cast_zero, hq0] at h
    rcases hpos with hL11 | hq1
    · have hj0 : j = 0 := by omega
      subst hj0; simpa using hq0
    · by_cases hL11 : L1 = 1
      · have hj0 : j = 0 := by omega
        subst hj0; simpa using hq0
      · have hs1_eq : s1 = 1 := by
          have h1 := hlin1 1 (by omega)
          simp only [zero_add, Nat.cast_zero, hq0, Nat.cast_one, mul_one] at h1
          rw [hq1] at h1
          exact h1.symm
        rw [h, hs1_eq, one_mul]
  -- Block 2 linear
  obtain ⟨s2, hs2, hlin2⟩ := block_linear hm q L1 L2 hL2 (by omega)
    (fun j hj => hno_break (L1 + j) (by omega) (by omega) (by omega) (by omega))
  -- Block 3 linear
  obtain ⟨s3, hs3, hlin3⟩ := block_linear hm q (L1 + L2) L3 hL3 (by omega)
    (fun j hj => hno_break (L1 + L2 + j) (by omega) (by omega) (by omega) (by omega))
  -- Choose canonical start a2 of Block 2's arc and rev2
  let rev2 : Bool := decide (s2 = -1)
  let c2 : ZMod (m + 1) := if rev2 then q (L1 : ZMod (m + 1)) - ((L2 - 1 : ℕ) : ZMod (m + 1)) else q (L1 : ZMod (m + 1))
  let a2 : ℕ := c2.val
  have ha2_lt : a2 < m + 1 := ZMod.val_lt c2
  have hB2_eq : ∀ j : ℕ, j < L2 →
      q ((L1 + j : ℕ) : ZMod (m + 1)) =
        if rev2 then ((a2 + (L2 - 1 - j) : ℕ) : ZMod (m + 1))
        else ((a2 + j : ℕ) : ZMod (m + 1)) := by
    intro j hj
    have h := hlin2 j hj
    by_cases hr2 : s2 = -1
    · have hrev : rev2 = true := by simp [rev2, hr2]
      simp only [hrev, ↓reduceIte]
      have ha2_cast : (a2 : ZMod (m + 1)) = q (L1 : ZMod (m + 1)) - ((L2 - 1 : ℕ) : ZMod (m + 1)) := by
        simp [a2, c2, hrev]
      rw [h, hr2]
      push_cast [Nat.cast_sub (show j ≤ L2 - 1 by omega), Nat.cast_sub (show 1 ≤ L2 by omega)]
      rw [ha2_cast]
      push_cast [Nat.cast_sub (show 1 ≤ L2 by omega)]
      ring
    · have hs2_1 : s2 = 1 := hs2.resolve_right hr2
      have hrev : rev2 = false := by simp [rev2, hr2]
      simp only [hrev, Bool.false_eq_true, ↓reduceIte]
      have ha2_cast : (a2 : ZMod (m + 1)) = q (L1 : ZMod (m + 1)) := by
        simp [a2, c2, hrev]
      rw [h, hs2_1, one_mul, Nat.cast_add, ha2_cast]
  -- Choose canonical start a3 of Block 3's arc and rev3
  let rev3 : Bool := decide (s3 = -1)
  let c3 : ZMod (m + 1) := if rev3 then q ((L1 + L2 : ℕ) : ZMod (m + 1)) - ((L3 - 1 : ℕ) : ZMod (m + 1))
    else q ((L1 + L2 : ℕ) : ZMod (m + 1))
  let a3 : ℕ := c3.val
  have ha3_lt : a3 < m + 1 := ZMod.val_lt c3
  have hB3_eq : ∀ j : ℕ, j < L3 →
      q ((L1 + L2 + j : ℕ) : ZMod (m + 1)) =
        if rev3 then ((a3 + (L3 - 1 - j) : ℕ) : ZMod (m + 1))
        else ((a3 + j : ℕ) : ZMod (m + 1)) := by
    intro j hj
    have h := hlin3 j hj
    by_cases hr3 : s3 = -1
    · have hrev : rev3 = true := by simp [rev3, hr3]
      simp only [hrev, ↓reduceIte]
      have ha3_cast : (a3 : ZMod (m + 1)) = q ((L1 + L2 : ℕ) : ZMod (m + 1)) - ((L3 - 1 : ℕ) : ZMod (m + 1)) := by
        simp [a3, c3, hrev]
      rw [h, hr3]
      push_cast [Nat.cast_sub (show j ≤ L3 - 1 by omega), Nat.cast_sub (show 1 ≤ L3 by omega)]
      rw [ha3_cast]
      push_cast [Nat.cast_sub (show 1 ≤ L3 by omega)]
      ring
    · have hs3_1 : s3 = 1 := hs3.resolve_right hr3
      have hrev : rev3 = false := by simp [rev3, hr3]
      simp only [hrev, Bool.false_eq_true, ↓reduceIte]
      have ha3_cast : (a3 : ZMod (m + 1)) = q ((L1 + L2 : ℕ) : ZMod (m + 1)) := by
        simp [a3, c3, hrev]
      rw [h, hs3_1, one_mul, ← ha3_cast, Nat.cast_add]
  -- Arcs 2 and 3 are disjoint from [0, L1)
  have h2_bounds : L1 ≤ a2 ∧ a2 + L2 ≤ m + 1 := by
    refine arc_disjoint_from_prefix hL1 hL2 (by omega) a2 ha2_lt ?_
    intro j hj i hi heq
    set j' := if rev2 then L2 - 1 - j else j
    have hj' : j' < L2 := by dsimp [j']; split_ifs <;> omega
    have hqj' : q ((L1 + j' : ℕ) : ZMod (m + 1)) = ((a2 + j : ℕ) : ZMod (m + 1)) := by
      rw [hB2_eq j' hj']
      dsimp [j']
      cases rev2
      · simp
      · simp only [↓reduceIte]
        have : L2 - 1 - (L2 - 1 - j) = j := by omega
        rw [this]
    rw [← hqj', ← hB1 i hi] at heq
    have hinj := q.injective heq
    have hv := congrArg ZMod.val hinj
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have h3_bounds : L1 ≤ a3 ∧ a3 + L3 ≤ m + 1 := by
    refine arc_disjoint_from_prefix hL1 hL3 (by omega) a3 ha3_lt ?_
    intro j hj i hi heq
    set j' := if rev3 then L3 - 1 - j else j
    have hj' : j' < L3 := by dsimp [j']; split_ifs <;> omega
    have hqj' : q ((L1 + L2 + j' : ℕ) : ZMod (m + 1)) = ((a3 + j : ℕ) : ZMod (m + 1)) := by
      rw [hB3_eq j' hj']
      dsimp [j']
      cases rev3
      · simp
      · simp only [↓reduceIte]
        have : L3 - 1 - (L3 - 1 - j) = j := by omega
        rw [this]
    rw [← hqj', ← hB1 i hi] at heq
    have hinj := q.injective heq
    have hv := congrArg ZMod.val hinj
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  -- Arcs 2 and 3 are disjoint from each other
  have h23_disj : a2 + L2 ≤ a3 ∨ a3 + L3 ≤ a2 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    let v := max a2 a3
    have hv2 : a2 ≤ v ∧ v < a2 + L2 := ⟨le_max_left _ _, by omega⟩
    have hv3 : a3 ≤ v ∧ v < a3 + L3 := ⟨le_max_right _ _, by omega⟩
    let j2 := if rev2 then L2 - 1 - (v - a2) else v - a2
    let j3 := if rev3 then L3 - 1 - (v - a3) else v - a3
    have hj2 : j2 < L2 := by dsimp [j2]; split_ifs <;> omega
    have hj3 : j3 < L3 := by dsimp [j3]; split_ifs <;> omega
    have hq2 : q ((L1 + j2 : ℕ) : ZMod (m + 1)) = (v : ZMod (m + 1)) := by
      rw [hB2_eq j2 hj2]
      dsimp [j2]
      cases rev2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : a2 + (v - a2) = v := by omega
        rw [this]
      · simp only [↓reduceIte]
        have : a2 + (L2 - 1 - (L2 - 1 - (v - a2))) = v := by omega
        rw [this]
    have hq3 : q ((L1 + L2 + j3 : ℕ) : ZMod (m + 1)) = (v : ZMod (m + 1)) := by
      rw [hB3_eq j3 hj3]
      dsimp [j3]
      cases rev3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : a3 + (v - a3) = v := by omega
        rw [this]
      · simp only [↓reduceIte]
        have : a3 + (L3 - 1 - (L3 - 1 - (v - a3))) = v := by omega
        rw [this]
    have hinj := q.injective (hq2.trans hq3.symm)
    have hv := congrArg ZMod.val hinj
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1) := by
    rcases h23_disj with h | h
    · left; omega
    · right; omega
  refine ⟨a2, a3, rev2, rev3, hpart, ?_⟩
  ext i
  have hi : i.val < m + 1 := ZMod.val_lt i
  have hival : ((i.val : ℕ) : ZMod (m + 1)) = i := ZMod.natCast_zmod_val i
  rw [mkBlockPerm_apply, mkBlockFun]
  by_cases hc1 : i.val < L1
  · simp only [hc1, ↓reduceIte]
    conv_lhs => rw [← hival]
    exact hB1 i.val hc1
  · by_cases hc2 : i.val < L1 + L2
    · simp only [hc1, hc2, ↓reduceIte]
      have hidx : L1 + (i.val - L1) = i.val := by omega
      have h := hB2_eq (i.val - L1) (by omega)
      rw [hidx, hival] at h
      rw [h]
      cases rev2
      · simp
      · simp only [↓reduceIte]
        congr 1; omega
    · simp only [hc1, hc2, ↓reduceIte]
      have hidx : L1 + L2 + (i.val - (L1 + L2)) = i.val := by omega
      have h := hB3_eq (i.val - (L1 + L2)) (by omega)
      rw [hidx, hival] at h
      rw [h]
      cases rev3
      · simp
      · simp only [↓reduceIte]
        congr 1; omega

/-! ### Checking the 8 patterns against the 3 break conditions -/

lemma eval_breaks_mkBlockPerm {L1 L2 a2 a3 : ℕ} (rev2 rev3 : Bool)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1)
    (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) :
    let q := mkBlockPerm rev2 rev3 hL1 hL2 hL12 hpart
    (q (((L1 - 1 : ℕ) : ZMod (m + 1)) + 1) - q ((L1 - 1 : ℕ) : ZMod (m + 1)) =
      (if rev2 then ((a2 + L2 - 1 : ℕ) : ZMod (m + 1)) else (a2 : ZMod (m + 1))) - ((L1 - 1 : ℕ) : ZMod (m + 1))) ∧
    (q (((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) + 1) - q ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) =
      (if rev3 then ((a3 + (m + 1 - L1 - L2) - 1 : ℕ) : ZMod (m + 1)) else (a3 : ZMod (m + 1))) -
      (if rev2 then (a2 : ZMod (m + 1)) else ((a2 + L2 - 1 : ℕ) : ZMod (m + 1)))) ∧
    (q ((-1 : ZMod (m + 1)) + 1) - q (-1 : ZMod (m + 1)) =
      - (if rev3 then (a3 : ZMod (m + 1)) else ((a3 + (m + 1 - L1 - L2) - 1 : ℕ) : ZMod (m + 1)))) := by
  dsimp only
  have h1 : (((L1 - 1 : ℕ) : ZMod (m + 1)) + 1) = (L1 : ZMod (m + 1)) := by
    rw [Nat.cast_sub hL1]; simp
  have h2 : (((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) + 1) = ((L1 + L2 : ℕ) : ZMod (m + 1)) := by
    rw [Nat.cast_sub (by omega)]; simp
  have h3 : (-1 : ZMod (m + 1)) = (m : ZMod (m + 1)) := by
    apply ZMod.val_injective (m + 1); rw [ZMod.val_neg_one, ZMod.val_natCast_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mkBlockPerm_eval_nat _ _ _ _ _ _ L1 (by omega),
      mkBlockPerm_eval_nat _ _ _ _ _ _ (L1 - 1) (by omega)]
    have hc1 : ¬ (L1 < L1) := by omega
    have hc2 : L1 < L1 + L2 := by omega
    have hc3 : L1 - 1 < L1 := by omega
    simp only [hc1, hc2, hc3, ↓reduceIte, Nat.sub_self, Nat.sub_zero, add_zero]
  · rw [h2, mkBlockPerm_eval_nat _ _ _ _ _ _ (L1 + L2) (by omega),
      mkBlockPerm_eval_nat _ _ _ _ _ _ (L1 + L2 - 1) (by omega)]
    have hc1 : ¬ (L1 + L2 < L1) := by omega
    have hc2 : ¬ (L1 + L2 < L1 + L2) := by omega
    have hc3 : ¬ (L1 + L2 - 1 < L1) := by omega
    have hc4 : L1 + L2 - 1 < L1 + L2 := by omega
    simp only [hc1, hc2, hc3, hc4, ↓reduceIte, Nat.sub_self, Nat.sub_zero, add_zero]
    have hs1 : a2 + L2 - 1 - (L1 + L2 - 1 - L1) = a2 := by omega
    have hs2 : a2 + (L1 + L2 - 1 - L1) = a2 + L2 - 1 := by omega
    cases rev2 <;> simp [hs1, hs2]
  · rw [neg_add_cancel, mkBlockPerm_zero, zero_sub, h3,
      mkBlockPerm_eval_nat _ _ _ _ _ _ m (by omega)]
    have hc1 : ¬ (m < L1) := by omega
    have hc2 : ¬ (m < L1 + L2) := by omega
    simp only [hc1, hc2, ↓reduceIte]
    have hs1 : a3 + (m + 1 - L1 - L2) - 1 - (m - (L1 + L2)) = a3 := by omega
    have hs2 : a3 + (m - (L1 + L2)) = a3 + (m + 1 - L1 - L2) - 1 := by omega
    cases rev3 <;> simp [hs1, hs2]

/-! ### Exact fiber cardinalities -/

lemma fiber_card_formula (hm : 4 ≤ m) {L1 L2 : ℕ}
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hL12 : L1 + L2 < m + 1) :
    let L3 := m + 1 - L1 - L2
    (fiber m L1 L2).card =
      if 2 ≤ L1 ∧ 2 ≤ L2 ∧ 2 ≤ L3 then 8
      else if (L1 = 1 ∧ 2 ≤ L2 ∧ 2 ≤ L3) ∨ (2 ≤ L1 ∧ L2 = 1 ∧ 2 ≤ L3) ∨ (2 ≤ L1 ∧ 2 ≤ L2 ∧ L3 = 1) then 2
      else 0 := by
  classical
  set L3 := m + 1 - L1 - L2
  have hL3 : 1 ≤ L3 := by omega
  have hpartA : (L1 = L1 ∧ L1 + L2 = L1 + L2) ∨ (L1 = m + 1 - L2 ∧ L1 + L2 = L1) :=
    Or.inl ⟨rfl, rfl⟩
  have hpartB : (m + 1 - L2 = L1 ∧ L1 = L1 + L2) ∨ (m + 1 - L2 = m + 1 - L2 ∧ L1 = L1) :=
    Or.inr ⟨rfl, rfl⟩
  let qA := mkBlockPerm (m := m) true true hL1 hL2 hL12 hpartA
  let qBpp := mkBlockPerm (m := m) false false hL1 hL2 hL12 hpartB
  let qBpm := mkBlockPerm (m := m) false true hL1 hL2 hL12 hpartB
  let qBmp := mkBlockPerm (m := m) true false hL1 hL2 hL12 hpartB
  -- Exact membership conditions for the 4 positive candidates
  have hmem_A : qA ∈ fiber m L1 L2 ↔ 2 ≤ L2 ∧ 2 ≤ L3 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨d1, d2, d3⟩ := eval_breaks_mkBlockPerm (m := m) true true hL1 hL2 hL12 hpartA
    simp only [isBreak, ↓reduceIte] at d1 d2 d3 ⊢
    rw [d1, d2, d3]
    have hd1 : ((L1 + L2 - 1 : ℕ) : ZMod (m + 1)) - ((L1 - 1 : ℕ) : ZMod (m + 1)) = (L2 : ZMod (m + 1)) := by
      push_cast [Nat.cast_sub (show 1 ≤ L1 + L2 by omega), Nat.cast_sub hL1]; ring
    have hd2 : ((L1 + L2 + (m + 1 - L1 - L2) - 1 : ℕ) : ZMod (m + 1)) - (L1 : ZMod (m + 1)) =
        ((m - L1 : ℕ) : ZMod (m + 1)) := by
      have : L1 + L2 + (m + 1 - L1 - L2) - 1 = m := by omega
      rw [this, Nat.cast_sub (by omega)]
    have hd3 : -((L1 + L2 : ℕ) : ZMod (m + 1)) = (L3 : ZMod (m + 1)) := by
      have : ((L1 + L2 + L3 : ℕ) : ZMod (m + 1)) = 0 := by
        have h : L1 + L2 + L3 = m + 1 := by omega
        rw [h, ZMod.natCast_self]
      push_cast at this ⊢
      linear_combination -this
    rw [hd1, hd2, hd3]
    constructor
    · rintro ⟨⟨h1a, _⟩, _, ⟨h3a, _⟩⟩
      constructor
      · by_contra hlt; have h : L2 = 1 := by omega
        rw [h] at h1a; exact h1a (by simp)
      · by_contra hlt; have h : L3 = 1 := by omega
        rw [h] at h3a; exact h3a (by simp)
    · rintro ⟨h2, h3⟩
      refine ⟨zmod_ne_one_and_neg_one_of_nat L2 h2 (by omega),
        zmod_ne_one_and_neg_one_of_nat (m - L1) (by omega) (by omega),
        zmod_ne_one_and_neg_one_of_nat L3 h3 (by omega)⟩
  have hmem_Bpp : qBpp ∈ fiber m L1 L2 ↔ 3 ≤ L1 + L2 ∧ 3 ≤ L2 + L3 ∧ 3 ≤ L1 + L3 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨d1, d2, d3⟩ := eval_breaks_mkBlockPerm (m := m) false false hL1 hL2 hL12 hpartB
    simp only [isBreak, Bool.false_eq_true, ↓reduceIte] at d1 d2 d3 ⊢
    rw [d1, d2, d3]
    have hd1 : ((m + 1 - L2 : ℕ) : ZMod (m + 1)) - ((L1 - 1 : ℕ) : ZMod (m + 1)) =
        ((L3 + 1 : ℕ) : ZMod (m + 1)) := by
      have : m + 1 - L2 = L1 + L3 := by omega
      rw [this]; push_cast [Nat.cast_sub hL1]; ring
    have hd2 : (L1 : ZMod (m + 1)) - ((m + 1 - L2 + L2 - 1 : ℕ) : ZMod (m + 1)) =
        ((L1 + 1 : ℕ) : ZMod (m + 1)) := by
      have : m + 1 - L2 + L2 - 1 = m := by omega
      rw [this]
      have hm0 : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
      push_cast at hm0 ⊢
      linear_combination -hm0
    have hd3 : -((L1 + (m + 1 - L1 - L2) - 1 : ℕ) : ZMod (m + 1)) =
        ((L2 + 1 : ℕ) : ZMod (m + 1)) := by
      have h : L1 + (m + 1 - L1 - L2) - 1 + (L2 + 1) = m + 1 := by omega
      have h0 : ((L1 + (m + 1 - L1 - L2) - 1 + (L2 + 1) : ℕ) : ZMod (m + 1)) = 0 := by
        rw [h, ZMod.natCast_self]
      push_cast at h0 ⊢
      linear_combination -h0
    rw [hd1, hd2, hd3]
    constructor
    · rintro ⟨⟨_, h1b⟩, ⟨_, h2b⟩, ⟨_, h3b⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt; have : L3 + 1 = m := by omega
        apply h1b; rw [this]; apply ZMod.val_injective (m + 1); rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one]
      · by_contra hlt; have : L1 + 1 = m := by omega
        apply h2b; rw [this]; apply ZMod.val_injective (m + 1); rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one]
      · by_contra hlt; have : L2 + 1 = m := by omega
        apply h3b; rw [this]; apply ZMod.val_injective (m + 1); rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one]
    · rintro ⟨h12, h23, h13⟩
      refine ⟨zmod_ne_one_and_neg_one_of_nat (L3 + 1) (by omega) (by omega),
        zmod_ne_one_and_neg_one_of_nat (L1 + 1) (by omega) (by omega),
        zmod_ne_one_and_neg_one_of_nat (L2 + 1) (by omega) (by omega)⟩
  have hmem_Bpm : qBpm ∈ fiber m L1 L2 ↔ 2 ≤ L1 ∧ 2 ≤ L2 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨d1, d2, d3⟩ := eval_breaks_mkBlockPerm (m := m) false true hL1 hL2 hL12 hpartB
    simp only [isBreak, Bool.false_eq_true, ↓reduceIte] at d1 d2 d3 ⊢
    rw [d1, d2, d3]
    have hd1 : ((m + 1 - L2 : ℕ) : ZMod (m + 1)) - ((L1 - 1 : ℕ) : ZMod (m + 1)) =
        ((L3 + 1 : ℕ) : ZMod (m + 1)) := by
      have : m + 1 - L2 = L1 + L3 := by omega
      rw [this]; push_cast [Nat.cast_sub hL1]; ring
    have hd2 : ((L1 + (m + 1 - L1 - L2) - 1 : ℕ) : ZMod (m + 1)) -
        ((m + 1 - L2 + L2 - 1 : ℕ) : ZMod (m + 1)) = -(L2 : ZMod (m + 1)) := by
      have h1 : m + 1 - L2 + L2 - 1 = m := by omega
      have h2 : L1 + (m + 1 - L1 - L2) - 1 + L2 = m := by omega
      rw [h1]
      have : ((L1 + (m + 1 - L1 - L2) - 1 + L2 : ℕ) : ZMod (m + 1)) = (m : ZMod (m + 1)) := by
        rw [h2]
      push_cast at this
      linear_combination this
    rw [hd1, hd2]
    constructor
    · rintro ⟨_, ⟨_, h2b⟩, ⟨_, h3b⟩⟩
      constructor
      · by_contra hlt; have h : L1 = 1 := by omega
        rw [h] at h3b; exact h3b (by simp)
      · by_contra hlt; have h : L2 = 1 := by omega
        rw [h] at h2b; exact h2b (by simp)
    · rintro ⟨h1, h2⟩
      refine ⟨zmod_ne_one_and_neg_one_of_nat (L3 + 1) (by omega) (by omega),
        zmod_neg_ne_one_and_neg_one_of_nat L2 h2 (by omega),
        zmod_neg_ne_one_and_neg_one_of_nat L1 h1 (by omega)⟩
  have hmem_Bmp : qBmp ∈ fiber m L1 L2 ↔ 2 ≤ L1 ∧ 2 ≤ L3 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨d1, d2, d3⟩ := eval_breaks_mkBlockPerm (m := m) true false hL1 hL2 hL12 hpartB
    simp only [isBreak, Bool.false_eq_true, ↓reduceIte] at d1 d2 d3 ⊢
    rw [d1, d2, d3]
    have hd1 : ((m + 1 - L2 + L2 - 1 : ℕ) : ZMod (m + 1)) - ((L1 - 1 : ℕ) : ZMod (m + 1)) =
        -(L1 : ZMod (m + 1)) := by
      have h1 : m + 1 - L2 + L2 - 1 = m := by omega
      rw [h1]
      have hm0 : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
      push_cast [Nat.cast_sub hL1] at hm0 ⊢
      linear_combination hm0
    have hd2 : (L1 : ZMod (m + 1)) - ((m + 1 - L2 : ℕ) : ZMod (m + 1)) = -(L3 : ZMod (m + 1)) := by
      have : m + 1 - L2 = L1 + L3 := by omega
      rw [this]; push_cast; ring
    have hd3 : -((L1 + (m + 1 - L1 - L2) - 1 : ℕ) : ZMod (m + 1)) =
        ((L2 + 1 : ℕ) : ZMod (m + 1)) := by
      have h : L1 + (m + 1 - L1 - L2) - 1 + (L2 + 1) = m + 1 := by omega
      have h0 : ((L1 + (m + 1 - L1 - L2) - 1 + (L2 + 1) : ℕ) : ZMod (m + 1)) = 0 := by
        rw [h, ZMod.natCast_self]
      push_cast at h0 ⊢
      linear_combination -h0
    rw [hd1, hd2, hd3]
    constructor
    · rintro ⟨⟨_, h1b⟩, ⟨_, h2b⟩, _⟩
      constructor
      · by_contra hlt; have h : L1 = 1 := by omega
        rw [h] at h1b; exact h1b (by simp)
      · by_contra hlt; have h : L3 = 1 := by omega
        rw [h] at h2b; exact h2b (by simp)
    · rintro ⟨h1, h3⟩
      refine ⟨zmod_neg_ne_one_and_neg_one_of_nat L1 h1 (by omega),
        zmod_neg_ne_one_and_neg_one_of_nat L3 h3 (by omega),
        zmod_ne_one_and_neg_one_of_nat (L2 + 1) (by omega) (by omega)⟩
  -- The other 4 patterns NEVER belong to fiber m L1 L2
  have hnot_App : mkBlockPerm (m := m) false false hL1 hL2 hL12 hpartA ∉ fiber m L1 L2 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨d1, _, _⟩ := eval_breaks_mkBlockPerm (m := m) false false hL1 hL2 hL12 hpartA
    simp only [isBreak, Bool.false_eq_true, ↓reduceIte] at d1 ⊢
    rintro ⟨⟨h1a, _⟩, _, _⟩
    rw [d1] at h1a
    apply h1a
    push_cast [Nat.cast_sub hL1]; ring
  have hnot_Apm : mkBlockPerm (m := m) false true hL1 hL2 hL12 hpartA ∉ fiber m L1 L2 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨d1, _, _⟩ := eval_breaks_mkBlockPerm (m := m) false true hL1 hL2 hL12 hpartA
    simp only [isBreak, Bool.false_eq_true, ↓reduceIte] at d1 ⊢
    rintro ⟨⟨h1a, _⟩, _, _⟩
    rw [d1] at h1a
    apply h1a
    push_cast [Nat.cast_sub hL1]; ring
  have hnot_Amp : mkBlockPerm (m := m) true false hL1 hL2 hL12 hpartA ∉ fiber m L1 L2 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨_, _, d3⟩ := eval_breaks_mkBlockPerm (m := m) true false hL1 hL2 hL12 hpartA
    simp only [isBreak, Bool.false_eq_true, ↓reduceIte] at d3 ⊢
    rintro ⟨_, _, ⟨h3a, _⟩⟩
    rw [d3] at h3a
    apply h3a
    have h : L1 + L2 + (m + 1 - L1 - L2) - 1 = m := by omega
    rw [h]
    have hm0 : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
    push_cast at hm0
    linear_combination -hm0
  have hnot_Bmm : mkBlockPerm (m := m) true true hL1 hL2 hL12 hpartB ∉ fiber m L1 L2 := by
    rw [mkBlockPerm_mem_fiber_iff]
    obtain ⟨_, d2, _⟩ := eval_breaks_mkBlockPerm (m := m) true true hL1 hL2 hL12 hpartB
    simp only [isBreak, ↓reduceIte] at d2 ⊢
    rintro ⟨_, ⟨_, h2b⟩, _⟩
    rw [d2] at h2b
    apply h2b
    have h : L1 + (m + 1 - L1 - L2) = m + 1 - L2 := by omega
    rw [h]
    push_cast [Nat.cast_sub (show 1 ≤ m + 1 - L2 by omega)]
    ring
  -- Every q ∈ fiber with (L1 = 1 ∨ q 1 = 1) is in {qA, qBpp, qBpm, qBmp}
  have hpos_mem : ∀ q ∈ fiber m L1 L2, (L1 = 1 ∨ q 1 = 1) →
      q = qA ∨ q = qBpp ∨ q = qBpm ∨ q = qBmp := by
    intro q hq hpos
    obtain ⟨a2, a3, rev2, rev3, hpart, rfl⟩ := fiber_pos_eq_mkBlockPerm hm hL1 hL2 hL12 q hq hpos
    rcases hpart with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases rev2 <;> cases rev3
      · exact absurd hq hnot_App
      · exact absurd hq hnot_Apm
      · exact absurd hq hnot_Amp
      · left; rfl
    · cases rev2 <;> cases rev3
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
      · exact absurd hq hnot_Bmm
  -- Negation preserves fiber
  have hneg_mem : ∀ q, negPerm q ∈ fiber m L1 L2 ↔ q ∈ fiber m L1 L2 := by
    intro q
    simp only [fiber, S0, Finset.mem_filter, Finset.mem_univ, true_and, breaks_negPerm]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      refine ⟨⟨?_, h1, h2⟩, h3⟩
      rw [negPerm_apply] at h0; exact neg_eq_zero.mp h0
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      exact ⟨⟨negPerm_zero q h0, h1, h2⟩, h3⟩
  -- For L1 ≥ 2, every q ∈ fiber has q 1 = 1 ∨ q 1 = -1
  have hq1_dich : 2 ≤ L1 → ∀ q ∈ fiber m L1 L2, q 1 = 1 ∨ q 1 = -1 := by
    intro h2 q hq
    simp only [fiber, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hq0, _, _⟩, hbr⟩
    have h0nb : ¬ isBreak q 0 := by
      intro hb
      have hm0 : (0 : ZMod (m + 1)) ∈ breaks q := by simp [breaks, hb]
      rw [hbr] at hm0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
      rcases hm0 with heq | heq | heq
      · have hv := congrArg ZMod.val heq
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
      · have hv := congrArg ZMod.val heq
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
      · have hv := congrArg ZMod.val heq
        rw [ZMod.val_zero, ZMod.val_neg_one] at hv; omega
    simp only [isBreak, not_and_or, not_ne_iff, zero_add, hq0, sub_zero] at h0nb
    exact h0nb
  -- Step helpers for distinguishing qA, qBpp, qBpm, qBmp
  have hstep2 : ∀ (a2 a3 : ℕ) (rev2 rev3 : Bool)
      (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) (h2 : 2 ≤ L2),
      mkBlockPerm (m := m) rev2 rev3 hL1 hL2 hL12 hpart ((L1 + 1 : ℕ) : ZMod (m + 1)) -
      mkBlockPerm (m := m) rev2 rev3 hL1 hL2 hL12 hpart (L1 : ZMod (m + 1)) =
      if rev2 then -1 else 1 := by
    intro a2 a3 rev2 rev3 hpart h2
    rw [mkBlockPerm_eval_nat _ _ _ _ _ _ (L1 + 1) (by omega),
      mkBlockPerm_eval_nat _ _ _ _ _ _ L1 (by omega)]
    have hc1 : ¬ (L1 + 1 < L1) := by omega
    have hc2 : L1 + 1 < L1 + L2 := by omega
    have hc3 : ¬ (L1 < L1) := by omega
    have hc4 : L1 < L1 + L2 := by omega
    simp only [hc1, hc2, hc3, hc4, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self, add_zero,
      Nat.sub_zero]
    cases rev2
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
    · simp only [↓reduceIte]
      have h : (a2 + L2 - 1 - 1) + 1 = a2 + L2 - 1 := by omega
      conv_lhs => rhs; rw [← h]
      push_cast; ring
  have hstep3 : ∀ (a2 a3 : ℕ) (rev2 rev3 : Bool)
      (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) (h3 : 2 ≤ L3),
      mkBlockPerm (m := m) rev2 rev3 hL1 hL2 hL12 hpart ((L1 + L2 + 1 : ℕ) : ZMod (m + 1)) -
      mkBlockPerm (m := m) rev2 rev3 hL1 hL2 hL12 hpart ((L1 + L2 : ℕ) : ZMod (m + 1)) =
      if rev3 then -1 else 1 := by
    intro a2 a3 rev2 rev3 hpart h3
    rw [mkBlockPerm_eval_nat _ _ _ _ _ _ (L1 + L2 + 1) (by omega),
      mkBlockPerm_eval_nat _ _ _ _ _ _ (L1 + L2) (by omega)]
    have hc1 : ¬ (L1 + L2 + 1 < L1) := by omega
    have hc2 : ¬ (L1 + L2 + 1 < L1 + L2) := by omega
    have hc3 : ¬ (L1 + L2 < L1) := by omega
    have hc4 : ¬ (L1 + L2 < L1 + L2) := by omega
    simp only [hc1, hc2, hc3, hc4, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self, add_zero,
      Nat.sub_zero]
    cases rev3
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
    · simp only [↓reduceIte]
      have h : (a3 + (m + 1 - L1 - L2) - 1 - 1) + 1 = a3 + (m + 1 - L1 - L2) - 1 := by omega
      conv_lhs => rhs; rw [← h]
      push_cast; ring
  have hq1_pos : ∀ (a2 a3 : ℕ) (rev2 rev3 : Bool)
      (hpart : (a2 = L1 ∧ a3 = L1 + L2) ∨ (a2 = m + 1 - L2 ∧ a3 = L1)) (h1 : 2 ≤ L1),
      mkBlockPerm (m := m) rev2 rev3 hL1 hL2 hL12 hpart 1 = 1 := by
    intro a2 a3 rev2 rev3 hpart h1
    have h := mkBlockPerm_eval_nat (m := m) rev2 rev3 hL1 hL2 hL12 hpart 1 (by omega)
    simpa [show 1 < L1 by omega] using h
  -- Split into the 3 cases
  dsimp only
  split_ifs with h0 h1
  · -- Case 0: L1 ≥ 2, L2 ≥ 2, L3 ≥ 2 -> 8 elements
    rcases h0 with ⟨h1, h2, h3⟩
    set posSet : Finset (Equiv.Perm (ZMod (m + 1))) := {qA, qBpp, qBpm, qBmp}
    set negSet : Finset (Equiv.Perm (ZMod (m + 1))) := posSet.image negPerm
    have hfib_eq : fiber m L1 L2 = posSet ∪ negSet := by
      ext q
      simp only [Finset.mem_union, posSet, negSet, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image]
      constructor
      · intro hq
        rcases hq1_dich h1 q hq with hq1 | hq1
        · left; exact hpos_mem q hq (Or.inr hq1)
        · right
          refine ⟨negPerm q, ?_, negPerm_involutive q⟩
          have hnq : negPerm q ∈ fiber m L1 L2 := (hneg_mem q).mpr hq
          have hnq1 : negPerm q 1 = 1 := by simp [negPerm_apply, hq1]
          exact hpos_mem (negPerm q) hnq (Or.inr hnq1)
      · rintro ((rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩)
        · exact hmem_A.mpr ⟨h2, h3⟩
        · exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
        · exact hmem_Bpm.mpr ⟨h1, h2⟩
        · exact hmem_Bmp.mpr ⟨h1, h3⟩
        · rw [hneg_mem]
          rcases hr with rfl | rfl | rfl | rfl
          · exact hmem_A.mpr ⟨h2, h3⟩
          · exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
          · exact hmem_Bpm.mpr ⟨h1, h2⟩
          · exact hmem_Bmp.mpr ⟨h1, h3⟩
    have hdisj : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]
      intro q hqp hqn
      simp only [posSet, Finset.mem_insert, Finset.mem_singleton] at hqp
      simp only [negSet, Finset.mem_image] at hqn
      rcases hqn with ⟨r, hr, rfl⟩
      have hq1 : negPerm r 1 = 1 := by
        rcases hqp with h | h | h | h <;> rw [h] <;> dsimp only [qA, qBpp, qBpm, qBmp] <;> exact hq1_pos _ _ _ _ _ h1
      have hr1 : r 1 = 1 := by
        simp only [posSet, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [qA, qBpp, qBpm, qBmp] <;> exact hq1_pos _ _ _ _ _ h1
      rw [negPerm_apply, hr1] at hq1
      exact zmod_one_ne_neg_one hm hq1.symm
    have hne : ∀ (p q : Equiv.Perm (ZMod (m + 1))),
        (p ((L1 + 1 : ℕ) : ZMod (m + 1)) - p (L1 : ZMod (m + 1)) ≠
         q ((L1 + 1 : ℕ) : ZMod (m + 1)) - q (L1 : ZMod (m + 1)) ∨
         p ((L1 + L2 + 1 : ℕ) : ZMod (m + 1)) - p ((L1 + L2 : ℕ) : ZMod (m + 1)) ≠
         q ((L1 + L2 + 1 : ℕ) : ZMod (m + 1)) - q ((L1 + L2 : ℕ) : ZMod (m + 1))) → p ≠ q := by
      intro p q h heq; subst heq; rcases h with h | h <;> exact h rfl
    have h1ne : (1 : ZMod (m + 1)) ≠ -1 := zmod_one_ne_neg_one hm
    have hpos_card : posSet.card = 4 := by
      have ha1 : qA ≠ qBpp := hne _ _ (Or.inl (by dsimp only [qA, qBpp]; rw [hstep2 _ _ _ _ _ h2, hstep2 _ _ _ _ _ h2]; simpa using h1ne.symm))
      have ha2 : qA ≠ qBpm := hne _ _ (Or.inl (by dsimp only [qA, qBpm]; rw [hstep2 _ _ _ _ _ h2, hstep2 _ _ _ _ _ h2]; simpa using h1ne.symm))
      have ha3 : qA ≠ qBmp := hne _ _ (Or.inr (by dsimp only [qA, qBmp]; rw [hstep3 _ _ _ _ _ h3, hstep3 _ _ _ _ _ h3]; simpa using h1ne.symm))
      have hb1 : qBpp ≠ qBpm := hne _ _ (Or.inr (by dsimp only [qBpp, qBpm]; rw [hstep3 _ _ _ _ _ h3, hstep3 _ _ _ _ _ h3]; simpa using h1ne))
      have hb2 : qBpp ≠ qBmp := hne _ _ (Or.inl (by dsimp only [qBpp, qBmp]; rw [hstep2 _ _ _ _ _ h2, hstep2 _ _ _ _ _ h2]; simpa using h1ne))
      have hc1 : qBpm ≠ qBmp := hne _ _ (Or.inl (by dsimp only [qBpm, qBmp]; rw [hstep2 _ _ _ _ _ h2, hstep2 _ _ _ _ _ h2]; simpa using h1ne))
      simp [posSet, Finset.card_insert_of_notMem, ha1, ha2, ha3, hb1, hb2, hc1]
    have hneg_card : negSet.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun p q h => by
        have := congrArg negPerm h; simpa [negPerm_involutive] using this), hpos_card]
    rw [hfib_eq, Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card]
  · -- Case 1: exactly one of L1, L2, L3 equals 1 -> 2 elements
    rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · -- L1 = 1, L2 ≥ 2, L3 ≥ 2 -> {qA, qBpp}
      have hfib_eq : fiber m L1 L2 = {qA, qBpp} := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hq
          rcases hpos_mem q hq (Or.inl h1) with rfl | rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exfalso; have := hmem_Bpm.mp hq; omega
          · exfalso; have := hmem_Bmp.mp hq; omega
        · rintro (rfl | rfl)
          · exact hmem_A.mpr ⟨h2, h3⟩
          · exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
      have hne : qA ≠ qBpp := by
        intro heq
        have hstep := congrArg (fun p : Equiv.Perm (ZMod (m + 1)) =>
          p ((L1 + 1 : ℕ) : ZMod (m + 1)) - p (L1 : ZMod (m + 1))) heq
        dsimp only [qA, qBpp] at hstep
        rw [hstep2 _ _ _ _ _ h2, hstep2 _ _ _ _ _ h2] at hstep
        exact zmod_one_ne_neg_one hm (by simpa using hstep.symm)
      rw [hfib_eq, Finset.card_pair hne]
    · -- L1 ≥ 2, L2 = 1, L3 ≥ 2 -> {qBpp, negPerm qBpp}
      have hBmp_eq : qBmp = qBpp := by
        ext i
        simp only [qBmp, qBpp, mkBlockPerm_apply, mkBlockFun]
        split_ifs <;> try rfl
        congr 1; omega
      have hfib_eq : fiber m L1 L2 = {qBpp, negPerm qBpp} := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hq
          rcases hq1_dich h1 q hq with hq1 | hq1
          · rcases hpos_mem q hq (Or.inr hq1) with rfl | rfl | rfl | rfl
            · exfalso; have := hmem_A.mp hq; omega
            · left; rfl
            · exfalso; have := hmem_Bpm.mp hq; omega
            · left; exact hBmp_eq
          · have hnq : negPerm q ∈ fiber m L1 L2 := (hneg_mem q).mpr hq
            have hnq1 : negPerm q 1 = 1 := by simp [negPerm_apply, hq1]
            rcases hpos_mem (negPerm q) hnq (Or.inr hnq1) with h | h | h | h
            · exfalso; rw [h] at hnq; have := hmem_A.mp hnq; omega
            · right; rw [← negPerm_involutive q, h]
            · exfalso; rw [h] at hnq; have := hmem_Bpm.mp hnq; omega
            · right; rw [← negPerm_involutive q, h, hBmp_eq]
        · rintro (rfl | rfl)
          · exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
          · rw [hneg_mem]; exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
      have hne : qBpp ≠ negPerm qBpp := by
        intro heq
        have h1v := congrArg (fun p : Equiv.Perm (ZMod (m + 1)) => p 1) heq
        rw [negPerm_apply] at h1v
        dsimp only [qBpp] at h1v
        rw [hq1_pos _ _ _ _ _ h1] at h1v
        exact zmod_one_ne_neg_one hm h1v
      rw [hfib_eq, Finset.card_pair hne]
    · -- L1 ≥ 2, L2 ≥ 2, L3 = 1 -> {qBpp, negPerm qBpp}
      have hBpm_eq : qBpm = qBpp := by
        ext i
        simp only [qBpm, qBpp, mkBlockPerm_apply, mkBlockFun]
        split_ifs <;> try rfl
        have hi : i.val < m + 1 := ZMod.val_lt i
        congr 1; omega
      have hfib_eq : fiber m L1 L2 = {qBpp, negPerm qBpp} := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hq
          rcases hq1_dich h1 q hq with hq1 | hq1
          · rcases hpos_mem q hq (Or.inr hq1) with rfl | rfl | rfl | rfl
            · exfalso; have := hmem_A.mp hq; omega
            · left; rfl
            · left; exact hBpm_eq
            · exfalso; have := hmem_Bmp.mp hq; omega
          · have hnq : negPerm q ∈ fiber m L1 L2 := (hneg_mem q).mpr hq
            have hnq1 : negPerm q 1 = 1 := by simp [negPerm_apply, hq1]
            rcases hpos_mem (negPerm q) hnq (Or.inr hnq1) with h | h | h | h
            · exfalso; rw [h] at hnq; have := hmem_A.mp hnq; omega
            · right; rw [← negPerm_involutive q, h]
            · right; rw [← negPerm_involutive q, h, hBpm_eq]
            · exfalso; rw [h] at hnq; have := hmem_Bmp.mp hnq; omega
        · rintro (rfl | rfl)
          · exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
          · rw [hneg_mem]; exact hmem_Bpp.mpr ⟨by omega, by omega, by omega⟩
      have hne : qBpp ≠ negPerm qBpp := by
        intro heq
        have h1v := congrArg (fun p : Equiv.Perm (ZMod (m + 1)) => p 1) heq
        rw [negPerm_apply] at h1v
        dsimp only [qBpp] at h1v
        rw [hq1_pos _ _ _ _ _ h1] at h1v
        exact zmod_one_ne_neg_one hm h1v
      rw [hfib_eq, Finset.card_pair hne]
  · -- Case 2: at least two of L1, L2, L3 equal 1 -> 0 elements
    have htwo : (L1 = 1 ∧ L2 = 1) ∨ (L1 = 1 ∧ L3 = 1) ∨ (L2 = 1 ∧ L3 = 1) := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hcontra : ∀ r ∈ fiber m L1 L2, (L1 = 1 ∨ r 1 = 1) → False := by
      intro r hr hpos
      rcases hpos_mem r hr hpos with rfl | rfl | rfl | rfl
      · have := hmem_A.mp hr; omega
      · have := hmem_Bpp.mp hr; omega
      · have := hmem_Bpm.mp hr; omega
      · have := hmem_Bmp.mp hr; omega
    by_cases hL1_1 : L1 = 1
    · exact hcontra q hq (Or.inl hL1_1)
    · rcases hq1_dich (by omega) q hq with hq1 | hq1
      · exact hcontra q hq (Or.inr hq1)
      · exact hcontra (negPerm q) ((hneg_mem q).mpr hq) (Or.inr (by simp [negPerm_apply, hq1]))

/-! ### Summing fiber cardinalities over `(L1, L2)` -/

lemma card_S0 (hm : 4 ≤ m) :
    (S0 m).card = 2 * (m - 3) * (2 * m - 5) := by
  classical
  set n := m + 1
  set idx : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => p.1 + p.2 < n)
  -- Partition S0 into fibers over idx
  have hpart : (S0 m).card = ∑ p ∈ idx, (fiber m p.1 p.2).card := by
    have hmaps : ∀ q ∈ S0 m,
        ∃ p ∈ idx, q ∈ fiber m p.1 p.2 := by
      intro q hq
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hq0, hbm1, hcard⟩
      set B' := (breaks q).erase (-1 : ZMod (m + 1))
      have hcard' : B'.card = 2 := by
        rw [Finset.card_erase_of_mem hbm1, hcard]
      obtain ⟨x, y, hxy, hB'⟩ := Finset.card_eq_two.mp hcard'
      have hx_ne : x ≠ -1 := fun h => by
        have : (-1 : ZMod (m + 1)) ∈ B' := by rw [hB', ← h]; simp
        exact Finset.notMem_erase _ _ this
      have hy_ne : y ≠ -1 := fun h => by
        have : (-1 : ZMod (m + 1)) ∈ B' := by rw [hB', ← h]; simp
        exact Finset.notMem_erase _ _ this
      have hxv : x.val < m := by
        have hlt : x.val < m + 1 := ZMod.val_lt x
        have hne : x.val ≠ m := fun h => hx_ne (ZMod.val_injective (m + 1) (by rw [ZMod.val_neg_one]; exact h))
        omega
      have hyv : y.val < m := by
        have hlt : y.val < m + 1 := ZMod.val_lt y
        have hne : y.val ≠ m := fun h => hy_ne (ZMod.val_injective (m + 1) (by rw [ZMod.val_neg_one]; exact h))
        omega
      have hxyv : x.val ≠ y.val := fun h => hxy (ZMod.val_injective (m + 1) h)
      set a := min x.val y.val
      set b := max x.val y.val
      have hab : a < b := by omega
      have hbm : b < m := by omega
      have hbr_eq : breaks q = {((a : ℕ) : ZMod (m + 1)), ((b : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))} := by
        have h1 : breaks q = insert (-1 : ZMod (m + 1)) B' := (Finset.insert_erase hbm1).symm
        rw [h1, hB']
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hlt : x.val ≤ y.val
        · have ha : (a : ZMod (m + 1)) = x := by
            dsimp [a]; rw [min_eq_left hlt, ZMod.natCast_zmod_val]
          have hb : (b : ZMod (m + 1)) = y := by
            dsimp [b]; rw [max_eq_right hlt, ZMod.natCast_zmod_val]
          rw [ha, hb]; tauto
        · have ha : (a : ZMod (m + 1)) = y := by
            dsimp [a]; rw [min_eq_right (le_of_not_ge hlt), ZMod.natCast_zmod_val]
          have hb : (b : ZMod (m + 1)) = x := by
            dsimp [b]; rw [max_eq_left (le_of_not_ge hlt), ZMod.natCast_zmod_val]
          rw [ha, hb]; tauto
      refine ⟨(a + 1, b - a), ?_, ?_⟩
      · simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · simp only [fiber, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hq0, hbm1, hcard⟩
        · rw [hbr_eq]
          have h1 : a + 1 - 1 = a := by omega
          have h2 : a + 1 + (b - a) - 1 = b := by omega
          rw [h1, h2]
    have hdisj : Set.PairwiseDisjoint (↑idx : Set (ℕ × ℕ)) (fun p => fiber m p.1 p.2) := by
      intro p hp r hr hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqp hqr
      simp only [Finset.mem_coe, idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hr
      simp only [fiber, Finset.mem_filter] at hqp hqr
      have heq := hqp.2.symm.trans hqr.2
      -- Extract the two non-(-1) elements and compare their vals
      have h1_mem : ((p.1 - 1 : ℕ) : ZMod (m + 1)) ∈
          ({((r.1 - 1 : ℕ) : ZMod (m + 1)), ((r.1 + r.2 - 1 : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))} :
            Finset (ZMod (m + 1))) := by rw [← heq]; simp
      have h2_mem : ((p.1 + p.2 - 1 : ℕ) : ZMod (m + 1)) ∈
          ({((r.1 - 1 : ℕ) : ZMod (m + 1)), ((r.1 + r.2 - 1 : ℕ) : ZMod (m + 1)), (-1 : ZMod (m + 1))} :
            Finset (ZMod (m + 1))) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
      have h1_val : p.1 - 1 = r.1 - 1 ∨ p.1 - 1 = r.1 + r.2 - 1 := by
        rcases h1_mem with h | h | h
        · left; have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
        · right; have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
        · exfalso; have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one] at hv; omega
      have h2_val : p.1 + p.2 - 1 = r.1 - 1 ∨ p.1 + p.2 - 1 = r.1 + r.2 - 1 := by
        rcases h2_mem with h | h | h
        · left; have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
        · right; have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
        · exfalso; have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_neg_one] at hv; omega
      have hp_eq : p = r := by
        ext <;> omega
      exact hne hp_eq
    have hunion : S0 m = idx.biUnion (fun p => fiber m p.1 p.2) := by
      ext q
      simp only [Finset.mem_biUnion]
      constructor
      · exact hmaps q
      · rintro ⟨p, _, hqp⟩
        exact (Finset.mem_filter.mp hqp).1
    rw [hunion, Finset.card_biUnion hdisj]
  rw [hpart]
  -- Evaluate the sum explicitly by splitting idx into the 4 nonempty subsets
  set A0 := idx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 2 ≤ n - p.1 - p.2)
  set A1 := idx.filter (fun p => p.1 = 1 ∧ 2 ≤ p.2 ∧ 2 ≤ n - p.1 - p.2)
  set A2 := idx.filter (fun p => 2 ≤ p.1 ∧ p.2 = 1 ∧ 2 ≤ n - p.1 - p.2)
  set A3 := idx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ n - p.1 - p.2 = 1)
  have hsum_eq : ∑ p ∈ idx, (fiber m p.1 p.2).card =
      8 * A0.card + 2 * A1.card + 2 * A2.card + 2 * A3.card := by
    have hval : ∀ p ∈ idx, (fiber m p.1 p.2).card =
        (if p ∈ A0 then 8 else 0) + (if p ∈ A1 then 2 else 0) +
        (if p ∈ A2 then 2 else 0) + (if p ∈ A3 then 2 else 0) := by
      intro p hp
      have hp' := hp
      simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp'
      rw [fiber_card_formula hm (by omega) (by omega) (by omega)]
      simp only [A0, A1, A2, A3, Finset.mem_filter, hp, true_and]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hval]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
    have hs0 : idx ∩ A0 = A0 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hs1 : idx ∩ A1 = A1 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hs2 : idx ∩ A2 = A2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hs3 : idx ∩ A3 = A3 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hs0, hs1, hs2, hs3]
    ring
  rw [hsum_eq]
  -- Cardinality of A1, A2, A3 is m - 3
  have hA1 : A1.card = m - 3 := by
    have heq : A1 = (Finset.Icc 2 (m - 2)).image (fun L2 => (1, L2)) := by
      ext ⟨a, b⟩
      simp only [A1, idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨b, by omega, h.2.1.symm, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), Nat.card_Icc]
    omega
  have hA2 : A2.card = m - 3 := by
    have heq : A2 = (Finset.Icc 2 (m - 2)).image (fun L1 => (L1, 1)) := by
      ext ⟨a, b⟩
      simp only [A2, idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨a, by omega, rfl, h.2.2.1.symm⟩
      · rintro ⟨x, hx, rfl, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  have hA3 : A3.card = m - 3 := by
    have heq : A3 = (Finset.Icc 2 (m - 2)).image (fun L1 => (L1, m - L1)) := by
      ext ⟨a, b⟩
      simp only [A3, idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨a, by omega, rfl, by omega⟩
      · rintro ⟨x, hx, rfl, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  -- Cardinality of A0: 2 * A0.card = (m - 3) * (m - 4)
  have hA0 : 2 * A0.card = (m - 3) * (m - 4) := by
    have heq : A0 = (Finset.range (m - 4)).biUnion (fun i =>
        (Finset.range (m - 4 - i)).image (fun j => (i + 2, j + 2))) := by
      ext ⟨a, b⟩
      simp only [A0, idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨a - 2, by omega, b - 2, by omega, by omega, by omega⟩
      · rintro ⟨i, hi, j, hj, rfl, rfl⟩
        omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m - 4)) : Set ℕ)
        (fun i => (Finset.range (m - 4 - i)).image (fun j => (i + 2, j + 2))) := by
      intro i _ k _ hik
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨j1, _, rfl, _⟩
      rcases h2 with ⟨j2, _, h, _⟩
      exact hik (by omega)
    rw [heq, Finset.card_biUnion hdisj]
    have hcard_each : ∀ i ∈ Finset.range (m - 4),
        ((Finset.range (m - 4 - i)).image (fun j => (i + 2, j + 2))).card = m - 4 - i := by
      intro i _
      rw [Finset.card_image_of_injective _ (fun x y h => by
        have := (Prod.mk.inj h).2; omega), Finset.card_range]
    rw [Finset.sum_congr rfl hcard_each]
    have hsum_tri : ∀ k : ℕ, 2 * ∑ i ∈ Finset.range k, (k - i) = (k + 1) * k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        have : ∑ x ∈ Finset.range k, (k + 1 - (x + 1)) = ∑ x ∈ Finset.range k, (k - x) :=
          Finset.sum_congr rfl (fun x _ => by omega)
        rw [this]
        have hstep : 2 * (∑ x ∈ Finset.range k, (k - x) + (k + 1 - 0)) =
            2 * ∑ x ∈ Finset.range k, (k - x) + 2 * (k + 1) := by omega
        rw [hstep, ih]
        ring
    have h := hsum_tri (m - 4)
    have hm3 : m - 4 + 1 = m - 3 := by omega
    rw [hm3] at h
    exact h
  have h8 : 8 * A0.card = 4 * (2 * A0.card) := by ring
  rw [h8, hA0, hA1, hA2, hA3]
  have h2m : 2 * m - 5 = 2 * (m - 4) + 3 := by omega
  rw [h2m]
  ring

end Part2

lemma entry_sub_three_formula {n : ℕ} (hn : 4 < n) :
    (entry n (n - 3) : ℚ) = Q ((n - 3 : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  have h2 := two_mul_entry (n := m + 1) (by omega) (m + 1 - 3)
  have hfilt : (Finset.univ.filter (fun p : Equiv.Perm (Fin (m + 1)) => kept p = m + 1 - 3)).card =
      (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => (breaks p).card = 3)).card := by
    let f : Equiv.Perm (Fin (m + 1)) → Equiv.Perm (ZMod (m + 1)) := fun p => p
    let g : Equiv.Perm (ZMod (m + 1)) → Equiv.Perm (Fin (m + 1)) := fun p => p
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (kept_eq_sub_three_iff hm (f p)).mp hp.2⟩
    · intro p _ q _ h; exact h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨g p, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (kept_eq_sub_three_iff hm p).mpr hp.2⟩
  have h3 := three_mul_card_breaks_eq_three (m := m)
  rw [← hfilt, ← h2, card_S0 hm] at h3
  -- Now h3 : 3 * (2 * entry (m + 1) (m + 1 - 3)) = (m + 1) * (m + 1) * (2 * (m - 3) * (2 * m - 5))
  have h3q : (3 * (2 * entry (m + 1) (m + 1 - 3)) : ℚ) =
      ((m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (2 * ((m - 3 : ℕ) : ℚ) * ((2 * m - 5 : ℕ) : ℚ)) := by
    exact_mod_cast h3
  have hm3 : ((m - 3 : ℕ) : ℚ) = (m : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h2m5 : ((2 * m - 5 : ℕ) : ℚ) = 2 * (m : ℚ) - 5 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm2 : ((m + 1 - 3 : ℕ) : ℚ) = (m : ℚ) - 2 := by
    have : m + 1 - 3 = m - 2 := by omega
    rw [this, Nat.cast_sub (by omega)]; norm_num
  rw [hm3, h2m5] at h3q
  unfold Q
  rw [hm2]
  push_cast at h3q ⊢
  linarith

end OMA.P_oeis_a326397_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a326397_c3.main := by
  refine ⟨⟨?_, OMA.P_oeis_a326397_c3.mean_tendsto⟩, ?_⟩
  · intro n hn
    exact OMA.P_oeis_a326397_c3.mean_formula hn
  · intro n hn
    exact OMA.P_oeis_a326397_c3.entry_sub_three_formula hn
