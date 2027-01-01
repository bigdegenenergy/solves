import OMAStatements.S_mo_475212_c2

open OMA.S_mo_475212_c2

theorem OMA.solution : type_of% @OMA.S_mo_475212_c2.main := by
  classical
  intro R inst
  let I := nilradical R
  change (IsAdicComplete I R ↔ _) ∧ _
  have hm {m n : ℕ} (h : m ≤ n) : I ^ n ≤ I ^ m :=
    Ideal.pow_le_pow_right h
  have hsmod (n : ℕ) (x y : R) :
      (x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)]) ↔ x - y ∈ I ^ n := by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, ← Ideal.one_eq_top, mul_one]
  have complete : IsAdicComplete I R ↔
      (∀ z : R, (∀ n : ℕ, z ∈ I ^ n) → z = 0) ∧
      (∀ f : ℕ → R, (∀ m n, m ≤ n → f m - f n ∈ I ^ m) →
        ∃ L : R, ∀ n, f n - L ∈ I ^ n) := by
    rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff]
    simp only [hsmod, sub_zero]
  have chain {f : ℕ → R} {p : ℕ → ℕ} (hp : Monotone p)
      (hf : ∀ n, f n - f (n + 1) ∈ I ^ p n) {m n : ℕ} (hmn : m ≤ n) :
      f m - f n ∈ I ^ p m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      convert (I ^ p m).add_mem ih (hm (hp h) (hf n)) using 1 <;> abel
  have cover (hc : IsAdicComplete I R) (P : ℕ → R → Prop)
      (hall : ∀ x ∈ I, ∃ d, P d x)
      (hclosed : ∀ d x, ¬ P d x → ∃ j, ∀ y, x - y ∈ I ^ j → ¬ P d y) :
      ∃ d k, 1 ≤ k ∧ ∃ s ∈ I, ∀ y, s - y ∈ I ^ k → P d y := by
    by_contra h
    push_neg at h
    have next (d : ℕ) (u : ℕ × I) :
        ∃ v : ℕ × I, u.1 < v.1 ∧ (u.2 : R) - v.2 ∈ I ^ u.1 ∧
          (∀ y, (v.2 : R) - y ∈ I ^ v.1 → ¬ P d y) := by
      rcases h d (max 1 u.1) (le_max_left ..) u.2 u.2.property with ⟨z, hz, hbad⟩
      have hzI : z ∈ I := by
        have hh : (u.2 : R) - z ∈ I := by
          simpa using hm (le_max_left 1 u.1) hz
        simpa using I.sub_mem u.2.property hh
      rcases hclosed d z hbad with ⟨j, hj⟩
      exact ⟨⟨max (u.1 + 1) j, ⟨z, hzI⟩⟩, by omega,
        hm (le_max_right 1 u.1) hz, fun y hy => hj y (hm (le_max_right ..) hy)⟩
    choose step hstep using next
    let u : ℕ → ℕ × I := Nat.rec (1, 0) step
    let p (n : ℕ) := (u n).1
    let f (n : ℕ) : R := (u n).2
    have hs (n : ℕ) := hstep n (u n)
    have hmono : Monotone p :=
      monotone_nat_of_le_succ fun n => (hs n).1.le
    have hindex (n : ℕ) : n ≤ p n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hs n).1)
    have hf {m n : ℕ} (hmn : m ≤ n) : f m - f n ∈ I ^ p m :=
      chain hmono (fun n => (hs n).2.1) hmn
    rcases (complete.mp hc).2 f (fun m n hmn => hm (hindex m) (hf hmn)) with ⟨L, hL⟩
    have hlI : L ∈ I := by
      have hz : f 1 - L ∈ I := by simpa using hL 1
      have hfI : f 1 ∈ I := (u 1).2.property
      simpa using I.sub_mem hfI hz
    rcases hall L hlI with ⟨d, hd⟩
    have hh := (I ^ p (d + 1)).add_mem (hf (hindex (d + 1))) (hL (p (d + 1)))
    apply (hs d).2.2 L _ hd
    convert hh using 1 <;> abel
  constructor
  · constructor
    · intro hc
      refine ⟨(complete.mp hc).1, ?_⟩
      have hall (x : R) (hx : x ∈ I) : ∃ d : ℕ, x ^ (d + 1) = 0 := by
        obtain ⟨d, hd⟩ := mem_nilradical.mp hx
        exact ⟨d, by rw [pow_succ, hd, zero_mul]⟩
      have hclosed (d : ℕ) (x : R) (hx : x ^ (d + 1) ≠ 0) :
          ∃ j : ℕ, ∀ y : R, x - y ∈ I ^ j → y ^ (d + 1) ≠ 0 := by
        obtain ⟨j, hj⟩ : ∃ j, x ^ (d + 1) ∉ I ^ j := by
          by_contra! hn
          exact hx ((complete.mp hc).1 _ hn)
        refine ⟨j, fun y hy hy0 => hj (?_ : x ^ (d + 1) ∈ I ^ j)⟩
        have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mpr hy
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_pow, he, ← map_pow, hy0, map_zero]
      obtain ⟨d, k, hk, s, hs, hball⟩ := cover hc (fun d x => x ^ (d + 1) = 0) hall hclosed
      refine ⟨k, d + 1 + (d + 1) - 1, by omega, ?_⟩
      intro a ha
      let f : ℕ → R := Nat.rec 0 (fun n z => z + a n)
      have fe (n : ℕ) : f (n + 1) = f n + a n := rfl
      have hf (j : ℕ) : f j - f (j + 1) ∈ I ^ j := by
        rw [fe]
        convert (I ^ j).neg_mem (ha j) using 1 <;> abel
      obtain ⟨L, hL⟩ := (complete.mp hc).2 f (fun m n h => chain monotone_id hf h)
      refine ⟨fun n => L - f n, fun n => ⟨?_, ?_, ?_⟩⟩
      · simpa using (I ^ n).neg_mem (hL n)
      · change (L - f n) - (L - f (n + 1)) = a n
        rw [fe]
        ring
      · intro hn
        let w := L - f n
        have hw : s - (s + w) ∈ I ^ k := by
          convert hm hn (hL n) using 1 <;> dsimp [w] <;> abel
        have h1 := hball (s + w) hw
        have h2 := hball s (by simp)
        have hneg : (-s) ^ (d + 1) = 0 := by rw [neg_pow, h2, mul_zero]
        have he := (Commute.all (s + w) (-s)).add_pow_add_eq_zero_of_pow_eq_zero h1 hneg
        convert he using 2 <;> abel
    · rintro ⟨hs, k, d, hd, hx⟩
      refine complete.mpr ⟨hs, fun f hf => ?_⟩
      obtain ⟨x, hx⟩ := hx (fun n => f (n + 1) - f n)
        (fun n => by simpa using (I ^ n).neg_mem (hf n (n + 1) (by omega)))
      have he (n : ℕ) : f 0 + x 0 = f n + x n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [ih]
          linear_combination (hx n).2.1
      refine ⟨f 0 + x 0, fun n => ?_⟩
      rw [he n]
      simpa using (I ^ n).neg_mem (hx n).1
  · intro hcount
    constructor
    · intro hc
      obtain ⟨e, he⟩ := Countable.exists_injective_nat I
      let P (d : ℕ) (x : R) := ∃ hx : x ∈ I, e ⟨x, hx⟩ = d
      have unique (d : ℕ) {x y : R} (hx : P d x) (hy : P d y) : x = y := by
        obtain ⟨hx, ex⟩ := hx
        obtain ⟨hy, ey⟩ := hy
        exact congrArg Subtype.val (he (ex.trans ey.symm))
      have hclosed (d : ℕ) (x : R) (hx : ¬ P d x) :
          ∃ j : ℕ, ∀ y, x - y ∈ I ^ j → ¬ P d y := by
        by_cases hex : ∃ y, P d y
        · obtain ⟨y, hy⟩ := hex
          obtain ⟨j, hj⟩ : ∃ j, x - y ∉ I ^ j := by
            by_contra! hn
            exact hx ((sub_eq_zero.mp ((complete.mp hc).1 _ hn)).symm ▸ hy)
          exact ⟨j, fun z hz hP => hj (unique d hP hy ▸ hz)⟩
        · exact ⟨0, fun y _ hy => hex ⟨y, hy⟩⟩
      obtain ⟨d, k, hk, s, hs, hb⟩ :=
        cover hc P (fun x hx => ⟨e ⟨x, hx⟩, hx, rfl⟩) hclosed
      refine ⟨k, le_antisymm (fun w hw => ?_) bot_le⟩
      rw [Submodule.mem_bot]
      have hsw : s - (s + w) ∈ I ^ k := by
        convert (I ^ k).neg_mem hw using 1 <;> abel
      have h := unique d (hb s (by simp)) (hb (s + w) hsw)
      linear_combination -h
    · rintro ⟨N, hN⟩
      change I ^ N = ⊥ at hN
      refine complete.mpr ⟨fun z hz => ?_, fun f hf => ⟨f N, fun n => ?_⟩⟩
      · simpa [hN] using hz N
      · by_cases hn : n ≤ N
        · exact hf n N hn
        · have hh := hf N n (by omega)
          rw [hN, Submodule.mem_bot, sub_eq_zero] at hh
          rw [hh, sub_self]
          exact (I ^ n).zero_mem
