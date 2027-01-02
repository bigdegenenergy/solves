import OMAStatements.S_oeis_a048669_c2

open OMA.S_oeis_a048669_c2

private noncomputable def series (l : List (ℂ × ℂ)) (x : ℤ) : ℂ :=
  (l.map fun (a, b) => a * b ^ x).sum

private theorem difference (l : List (ℂ × ℂ)) (b : ℂ) (x : ℤ)
    (hn : ∀ w ∈ l, w.2 ≠ 0) :
    series (l.map fun (a,c) => (a * (c - b), c)) x = series l (x+1) - b * series l x := by
  induction l with
  | nil => simp [series]
  | cons w l ih =>
    rcases w with ⟨a,c⟩
    have hc := hn (a,c) (by simp)
    have ht := ih (fun v hv => hn v (by simp [hv]))
    simp only [series, List.map_cons, List.sum_cons] at ht ⊢
    rw [ht, zpow_add_one₀ hc]
    ring

private theorem vanish (l : List (ℂ × ℂ)) (i : ℤ) (N : ℕ)
    (hlen : l.length = N) (hn : ∀ w ∈ l, w.2 ≠ 0)
    (h : ∀ k : ℕ, k < N → series l (i + k) = 0) :
    ∀ k : ℕ, series l (i + k) = 0 := by
  induction N generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp hlen, series]
  | succ N ih =>
    cases l with
    | nil => simp at hlen
    | cons w l =>
      let d := l.map fun (a,b) => (a * (b - w.2), b)
      have step (x : ℤ) : series d x = series (w :: l) (x + 1) - w.2 * series (w :: l) x := by
        rw [difference l w.2 x (fun v hv => hn v (by simp [hv]))]
        simp only [series, List.map_cons, List.sum_cons, zpow_add_one₀ (hn w (by simp))]
        cases w
        ring
      have hd (k : ℕ) (hk : k < N) : series d (i+k) = 0 := by
        rw [step, ← show i + ((k+1 : ℕ) : ℤ) = i + k + 1 by push_cast; ring,
          h (k+1) (by omega), h k (by omega)]
        ring
      have hn' (v : ℂ × ℂ) (hv : v ∈ d) : v.2 ≠ 0 := by
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hv
        rcases w' with ⟨a,b⟩
        exact hn (a,b) (by simp [hw'])
      have hlen' : d.length = N := by simpa [d] using hlen
      have hall : ∀ k : ℕ, series d (i+k) = 0 := by apply ih <;> assumption
      intro k
      induction k with
      | zero => exact h 0 (by omega)
      | succ k hk =>
        have he := hall k
        rw [step, hk, mul_zero, sub_zero] at he
        convert he using 2 <;> push_cast <;> ring

private theorem cop (n : ℕ) (hn : n ≠ 0) (x : ℤ) :
    Int.gcd x n = 1 ↔ ∀ p ∈ n.primeFactors, ¬ (p : ℤ) ∣ x := by
  have hd : ∀ p : ℕ, p ∣ Int.gcd x n ↔ (p : ℤ) ∣ x ∧ p ∣ n := by
    intro p
    constructor
    · intro hp
      have hpi : (p : ℤ) ∣ (Int.gcd x n : ℤ) := by exact_mod_cast hp
      exact ⟨dvd_trans hpi (Int.gcd_dvd_left x n),
        by exact_mod_cast dvd_trans hpi (Int.gcd_dvd_right x n)⟩
    · rintro ⟨hx, hnat⟩
      have hni : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hnat
      exact_mod_cast Int.dvd_gcd hx hni
  constructor
  · intro h p hp hx
    have hm := Nat.mem_primeFactors.mp hp
    have := (hd p).2 ⟨hx, hm.2.1⟩
    rw [h] at this
    exact hm.1.ne_one (Nat.dvd_one.mp this)
  · intro h
    by_contra hh
    have hp := Nat.minFac_prime hh
    have hf := (hd _).1 (Nat.minFac_dvd (Int.gcd x n))
    exact h _ (Nat.mem_primeFactors.mpr ⟨hp, hf.2, hn⟩) hf.1

private theorem upper (n : ℕ) (hn : n ≠ 0) : Hits n (2 ^ n.primeFactors.card) := by
  classical
  let r (p : ℕ) := Complex.exp (2 * Real.pi * Complex.I / p)
  have root p (hp : p ∈ n.primeFactors) : IsPrimitiveRoot (r p) p := by
    exact Complex.isPrimitiveRoot_exp p (Nat.prime_of_mem_primeFactors hp).ne_zero
  have expand (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      ∃ l : List (ℂ × ℂ), l.length = 2 ^ s.card ∧ (∀ w ∈ l, w.2 ≠ 0) ∧
        ∀ x : ℤ, series l x = ∏ p ∈ s, (1 - r p ^ x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[(1,1)], by simp, by simp, by simp [series]⟩
    | @insert p s hp ih =>
      obtain ⟨l, hl, hnz, he⟩ := ih (fun q hq => hs (Finset.mem_insert_of_mem hq))
      have hr : r p ≠ 0 := Complex.exp_ne_zero _
      have map (x : ℤ) :
          series (l.map fun (a,b) => (-a, r p * b)) x = -(r p ^ x) * series l x := by
        clear hl hnz he
        induction l with
        | nil => simp [series]
        | cons w l ih =>
          rcases w with ⟨a,b⟩
          simp only [List.map_cons, series, List.sum_cons, mul_zpow] at *
          rw [ih]
          ring
      refine ⟨l ++ l.map (fun (a,b) => (-a, r p * b)), ?_, ?_, fun x => ?_⟩
      · simp [Finset.card_insert_of_notMem hp, pow_succ, hl, Nat.mul_two]
      · intro w hw
        rcases List.mem_append.mp hw with hh | hh
        · exact hnz w hh
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
          rcases v with ⟨a,b⟩
          exact mul_ne_zero hr (hnz (a,b) hv)
      · rw [show series (l ++ l.map (fun (a,b) => (-a, r p * b))) x =
            series l x + series (l.map (fun (a,b) => (-a, r p * b))) x by
            simp [series, List.sum_append]]
        rw [map, he, Finset.prod_insert hp]
        ring
  obtain ⟨l, hl, hnz, he⟩ := expand n.primeFactors (fun _ h => h)
  intro i
  by_contra! h
  have hz := vanish l i _ hl hnz (fun k hk => by
    rw [he]
    have hh : Int.gcd (i + k) n ≠ 1 := h _ (by omega) (by omega)
    have hnot : ¬ (∀ p ∈ n.primeFactors, ¬ (p : ℤ) ∣ i + (k : ℤ)) :=
      fun hgood => hh ((cop n hn _).mpr hgood)
    push_neg at hnot
    obtain ⟨p, hp, hd⟩ := hnot
    exact Finset.prod_eq_zero hp (sub_eq_zero.mpr (((root p hp).zpow_eq_one_iff_dvd _).2 hd).symm))
  let k := ((1-i) % n).toNat
  have hk : (k : ℤ) = (1-i) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn))
  have hm : (n : ℤ) ∣ i + k - 1 := by
    use -((1-i) / n)
    rw [hk]
    linarith [Int.emod_add_mul_ediv (1-i) (n : ℤ)]
  obtain ⟨p, hp, hpz⟩ := Finset.prod_eq_zero_iff.mp (he _ ▸ hz k)
  have hdiv := ((root p hp).zpow_eq_one_iff_dvd _).1 (sub_eq_zero.mp hpz).symm
  have hn' : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hone : (p : ℤ) ∣ 1 := by
    rw [← show i + (k : ℤ) - (i + k - 1) = 1 by ring]
    exact dvd_sub hdiv (dvd_trans hn' hm)
  exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp (by exact_mod_cast hone))

private theorem bounds (n B : ℕ) (h : Hits n B) :
    IsGreatest {d : ℕ | IsGap n d} (g n) ∧ IsLeast {L : ℕ | Hits n L} (g n) := by
  have le_hit {d L : ℕ} (hd : IsGap n d) (hL : Hits n L) : d ≤ L := by
    obtain ⟨x,y,hxy,hx,hy,hno,he⟩ := hd
    obtain ⟨z,hz,hz',hc⟩ := hL (x+1)
    by_contra! hh
    exact hno z (by omega) (by omega) hc
  have around (i : ℤ) : ∃ d, IsGap n d ∧ ∃ y : ℤ, i ≤ y ∧ y < i + d ∧ Int.gcd y n = 1 := by
    let P (k : ℕ) := Int.gcd (i - 1 - k) n = 1
    let Q (k : ℕ) := Int.gcd (i + k) n = 1
    have hp : ∃ k, P k := by
      obtain ⟨z,hz,hz',hc⟩ := h (i-B)
      exact ⟨(i-1-z).toNat, by dsimp [P]; convert hc using 2 <;> omega⟩
    have hq : ∃ k, Q k := by
      obtain ⟨z,hz,hz',hc⟩ := h i
      exact ⟨(z-i).toNat, by dsimp [Q]; convert hc using 2 <;> omega⟩
    let a := Nat.find hp
    let b := Nat.find hq
    refine ⟨a+b+1, ⟨i-1-a,i+b,by omega,Nat.find_spec hp,Nat.find_spec hq,?_,by push_cast; ring⟩,
      i+b,by omega,by omega,Nat.find_spec hq⟩
    intro z hz hz' hc
    by_cases hi : z < i
    · exact Nat.find_min hp (m := (i-1-z).toNat) (by omega) (by dsimp [P]; convert hc using 2 <;> omega)
    · exact Nat.find_min hq (m := (z-i).toNat) (by omega) (by dsimp [Q]; convert hc using 2 <;> omega)
  have hne : {d : ℕ | IsGap n d}.Nonempty := by
    obtain ⟨d,hd,_⟩ := around 0
    exact ⟨d,hd⟩
  have hb : BddAbove {d : ℕ | IsGap n d} := ⟨B, fun _ hd => le_hit hd h⟩
  have hg : IsGreatest {d : ℕ | IsGap n d} (g n) := by
    unfold g
    exact ⟨Nat.sSup_mem hne hb, fun _ hd => le_csSup hb hd⟩
  refine ⟨hg, ?_, fun L hL => le_hit hg.1 hL⟩
  intro i
  obtain ⟨d,hd,y,hy,hy',hc⟩ := around i
  have hle := hg.2 hd
  exact ⟨y,hy,by omega,hc⟩

private theorem rad_eq (n : ℕ) (hn : n ≠ 0) : g n = g (∏ p ∈ n.primeFactors, p) := by
  let m := ∏ p ∈ n.primeFactors, p
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have eq (x : ℤ) : Int.gcd x n = 1 ↔ Int.gcd x m = 1 := by
    rw [cop n hn, cop m hm, Nat.primeFactors_prod_primeFactors n]
  have eq' (x : ℤ) : Int.gcd x n ≠ 1 ↔ Int.gcd x m ≠ 1 := not_congr (eq x)
  unfold g
  congr 1
  ext d
  change IsGap n d ↔ IsGap m d
  simp only [IsGap, eq', eq]

private theorem lower (n : ℕ) (hn : n ≠ 0) : n.primeFactors.card + 1 ≤ g n := by
  classical
  let s := n.primeFactors
  let e := s.equivFin
  let k (p : ℕ) := if hp : p ∈ s then (e ⟨p,hp⟩).val else 0
  have pair : Set.Pairwise (↑s : Set ℕ) fun p q => Nat.Coprime p q := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne
  obtain ⟨a,ha⟩ : ∃ a : ℕ, ∀ p ∈ s, a ≡ (p - k p % p) [MOD p] := by
    exact ⟨_, (Nat.chineseRemainderOfFinset (fun p => p - k p % p) id s
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) pair).property⟩
  change s.card + 1 ≤ g n
  by_contra! h
  have hg := (bounds n _ (upper n hn)).2.1
  obtain ⟨j,hj,hj',hc⟩ := hg a
  let t : Fin s.card := ⟨(j-a).toNat, by omega⟩
  let p := e.symm t
  have hk : k p.val = t.val := by simp [k,p]
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hd : (p.val : ℤ) ∣ j := by
    have haa := ha p.val p.property
    have hmod := Nat.mod_lt (k p.val) hp.pos
    have h1 : p.val ∣ a + k p.val := by
      apply Nat.modEq_zero_iff_dvd.mp
      have he := haa.add_right (k p.val % p.val)
      rw [Nat.sub_add_cancel (Nat.le_of_lt hmod)] at he
      simpa [Nat.ModEq, Nat.add_mod] using he
    have hjk : j = (↑(a + k p.val) : ℤ) := by rw [hk]; dsimp [t]; omega
    rw [hjk]
    exact_mod_cast h1
  exact (cop n hn j).mp hc _ p.property hd

theorem OMA.solution : type_of% @OMA.S_oeis_a048669_c2.main := by
  have hi n (hn : 1 ≤ n) := bounds n _ (upper n (by omega : n ≠ 0))
  have hu n (hn : 1 ≤ n) := (hi n hn).2.2 (upper n (by omega))
  have hl n (hn : 1 ≤ n) := lower n (by omega)
  refine ⟨hi, fun n hn => rad_eq n (by omega), hu, hl, ?_, ?_⟩
  · intro p hp
    have h1 := hu p hp.one_lt.le
    have h2 := hl p hp.one_lt.le
    rw [hp.primeFactors] at h1 h2
    simp at h1 h2
    omega
  · have h1 := hu 1 (by decide)
    have h1' := hl 1 (by decide)
    norm_num at h1 h1'
    have h6 := hu 6 (by decide)
    have h6' := (hi 6 (by decide)).1.2 (show IsGap 6 4 from
      ⟨1,5,by decide,by decide,by decide,fun z h hz => by interval_cases z <;> decide,by decide⟩)
    have h6c : (6 : ℕ).primeFactors.card = 2 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
        (show Nat.Prime 2 by decide).primeFactors, (show Nat.Prime 3 by decide).primeFactors]
      decide
    rw [h6c] at h6
    have h15 := hl 15 (by decide)
    have h15c : (15 : ℕ).primeFactors.card = 2 := by
      rw [show (15 : ℕ) = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
        (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 5 by decide).primeFactors]
      decide
    rw [h15c] at h15
    have h15' := (hi 15 (by decide)).2.2 (show Hits 15 3 from by
      intro i
      have h0 : 0 ≤ i % 15 := Int.emod_nonneg _ (by decide)
      have hlt : i % 15 < 15 := Int.emod_lt_of_pos _ (by decide)
      have aux (k : ℕ) (hk : k < 3) (hc : Int.gcd (i % 15 + k) 15 = 1) : ∃ j : ℤ, i ≤ j ∧ j < i + 3 ∧ Int.gcd j 15 = 1 := by
        refine ⟨i+k,by omega,by omega,?_⟩
        rw [← Int.gcd_emod (i+k) 15, show (i + k) % 15 = (i % 15 + k) % 15 by simp [Int.add_emod], Int.gcd_emod]
        exact hc
      generalize i % 15 = r at aux h0 hlt
      interval_cases r <;> first | exact aux 0 (by decide) (by decide) | exact aux 1 (by decide) (by decide) | exact aux 2 (by decide) (by decide))
    change 4 ≤ g 6 at h6'
    omega
