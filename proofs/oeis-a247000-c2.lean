import OMAStatements.S_oeis_a247000_c2

namespace OMA.P_oeis_a247000_c2

open OMA.S_oeis_a247000_c2

-- Section A: Periodic functions and circular factors

def bitW (n w : ℕ) (t : ℕ) : Bool := w.testBit (t % n)

lemma bitW_periodic (n w t : ℕ) : bitW n w (t + n) = bitW n w t := by
  simp [bitW]

lemma periodic_mod {f : ℕ → Bool} {n : ℕ} (hn : 0 < n) (hf : ∀ t, f (t + n) = f t) :
    ∀ t, f (t % n) = f t := by
  intro t
  have h1 : ∀ q r, f (r + q * n) = f r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have : r + (q + 1) * n = (r + q * n) + n := by ring
      rw [this, hf, ih]
  have hdiv := (Nat.mod_add_div t n).symm
  have := h1 (t / n) (t % n)
  rw [Nat.mul_comm] at this
  rw [← this, Nat.mod_add_div]

lemma periodic_of_mod_eq {f : ℕ → Bool} {n : ℕ} (hn : 0 < n) (hf : ∀ t, f (t + n) = f t)
    {a b : ℕ} (h : a % n = b % n) : f a = f b := by
  rw [← periodic_mod hn hf a, ← periodic_mod hn hf b, h]

def cfac (f : ℕ → Bool) (i m : ℕ) : List Bool :=
  (List.range m).map (fun k => f (i + k))

lemma cfac_length (f : ℕ → Bool) (i m : ℕ) : (cfac f i m).length = m := by
  simp [cfac]

lemma cfac_getElem (f : ℕ → Bool) (i m k : ℕ) (hk : k < (cfac f i m).length) :
    (cfac f i m)[k] = f (i + k) := by
  simp [cfac]

lemma cfac_eq_iff {f g : ℕ → Bool} {i j m : ℕ} :
    cfac f i m = cfac g j m ↔ ∀ k < m, f (i + k) = g (j + k) := by
  constructor
  · intro h k hk
    have h1 := congrArg (fun l => l[k]?) h
    simp [cfac, hk] at h1
    exact h1
  · intro h
    apply List.ext_getElem
    · simp [cfac]
    · intro k hk1 hk2
      simp only [cfac_length] at hk1
      rw [cfac_getElem, cfac_getElem]
      exact h k hk1

lemma cfac_bitW (n w i m : ℕ) : cfac (bitW n w) i m = factor n w i m := rfl

lemma cfac_periodic {f : ℕ → Bool} {n : ℕ} (hf : ∀ t, f (t + n) = f t) (i m : ℕ) :
    cfac f (i + n) m = cfac f i m := by
  rw [cfac_eq_iff]
  intro k _
  have : i + n + k = (i + k) + n := by omega
  rw [this, hf]

lemma cfac_mod {f : ℕ → Bool} {n : ℕ} (hn : 0 < n) (hf : ∀ t, f (t + n) = f t) (i m : ℕ) :
    cfac f (i % n) m = cfac f i m := by
  rw [cfac_eq_iff]
  intro k _
  apply periodic_of_mod_eq hn hf
  simp [Nat.add_mod]

lemma cfac_take (f : ℕ → Bool) (i m r : ℕ) (hr : r ≤ m) :
    (cfac f i m).take r = cfac f i r := by
  apply List.ext_getElem
  · simp [cfac, hr]
  · intro k hk1 hk2
    simp [cfac]

lemma cfac_drop (f : ℕ → Bool) (i m r : ℕ) (hr : r ≤ m) :
    (cfac f i m).drop r = cfac f (i + r) (m - r) := by
  apply List.ext_getElem
  · simp [cfac]
  · intro k hk1 hk2
    simp [cfac, Nat.add_assoc]

lemma cfac_append (f : ℕ → Bool) (i m₁ m₂ : ℕ) :
    cfac f i m₁ ++ cfac f (i + m₁) m₂ = cfac f i (m₁ + m₂) := by
  apply List.ext_getElem
  · simp [cfac]
  · intro k hk1 hk2
    simp only [List.length_append, cfac_length] at hk1
    by_cases hk : k < m₁
    · rw [List.getElem_append_left (by simp [cfac, hk])]
      simp [cfac]
    · rw [List.getElem_append_right (by simp [cfac]; omega)]
      simp only [cfac_length, cfac_getElem]
      congr 1; omega

lemma cfac_snoc (f : ℕ → Bool) (i m : ℕ) :
    cfac f i (m + 1) = cfac f i m ++ [f (i + m)] := by
  have h := (cfac_append f i m 1).symm
  simpa [cfac] using h

def facs (n : ℕ) (f : ℕ → Bool) (m : ℕ) : Finset (List Bool) :=
  (Finset.range n).image (fun i => cfac f i m)

lemma mem_facs_iff {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {m : ℕ} {l : List Bool} :
    l ∈ facs n f m ↔ ∃ i, cfac f i m = l := by
  simp only [facs, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i % n, Nat.mod_lt i hn, cfac_mod hn hf i m⟩

lemma cfac_mem_facs {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    (i m : ℕ) : cfac f i m ∈ facs n f m :=
  (mem_facs_iff hn hf).2 ⟨i, rfl⟩

lemma facs_card_le (n : ℕ) (f : ℕ → Bool) (m : ℕ) : (facs n f m).card ≤ n := by
  calc (facs n f m).card ≤ (Finset.range n).card := Finset.card_image_le
    _ = n := Finset.card_range n

lemma length_of_mem_facs {n m : ℕ} {f : ℕ → Bool} {l : List Bool} (hl : l ∈ facs n f m) :
    l.length = m := by
  simp only [facs, Finset.mem_image] at hl
  rcases hl with ⟨i, _, rfl⟩
  exact cfac_length f i m

def cpals (n : ℕ) (f : ℕ → Bool) : Finset (List Bool) :=
  ((Finset.range n ×ˢ Finset.Icc 1 n).image fun p => cfac f p.1 p.2).filter
    fun l => l = l.reverse

lemma cpals_bitW (n w : ℕ) : cpals n (bitW n w) = pals n w := rfl

lemma cpals_eq_biUnion (n : ℕ) (f : ℕ → Bool) :
    cpals n f = (Finset.Icc 1 n).biUnion fun m => (facs n f m).filter fun l => l = l.reverse := by
  ext l
  simp only [cpals, facs, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro ⟨⟨i, m, ⟨hi, hm1, hm2⟩, rfl⟩, hrev⟩
    exact ⟨m, ⟨hm1, hm2⟩, ⟨i, hi, rfl⟩, hrev⟩
  · rintro ⟨m, ⟨hm1, hm2⟩, ⟨i, hi, rfl⟩, hrev⟩
    exact ⟨⟨i, m, ⟨hi, hm1, hm2⟩, rfl⟩, hrev⟩

lemma cpals_card_eq_sum (n : ℕ) (f : ℕ → Bool) :
    (cpals n f).card = ∑ m ∈ Finset.Icc 1 n, ((facs n f m).filter fun l => l = l.reverse).card := by
  rw [cpals_eq_biUnion, Finset.card_biUnion]
  intro m₁ _ m₂ _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l h1 h2
  have hl1 := length_of_mem_facs (Finset.mem_filter.1 h1).1
  have hl2 := length_of_mem_facs (Finset.mem_filter.1 h2).1
  exact hne (hl1.symm.trans hl2)

def revF (n : ℕ) (f : ℕ → Bool) (t : ℕ) : Bool := f (n - 1 - t % n)

lemma revF_periodic (n : ℕ) (f : ℕ → Bool) (t : ℕ) : revF n f (t + n) = revF n f t := by
  simp [revF]

lemma cfac_reverse_eq {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    (i m : ℕ) :
    (cfac f i m).reverse = cfac (revF n f) (n - (i + m) % n) m := by
  apply List.ext_getElem
  · simp [cfac]
  · intro k hk1 hk2
    simp only [List.length_reverse, cfac_length] at hk1
    rw [List.getElem_reverse, cfac_getElem, cfac_getElem]
    simp only [cfac_length, revF]
    apply periodic_of_mod_eq hn hf
    have hlt : (i + m) % n < n := Nat.mod_lt _ hn
    have hlt2 : (n - (i + m) % n + k) % n < n := Nat.mod_lt _ hn
    have h1 : ((n - 1 - (n - (i + m) % n + k) % n) + (n - (i + m) % n + k)) % n = (n - 1) % n := by
      have hsub : (n - 1 - (n - (i + m) % n + k) % n) + (n - (i + m) % n + k) % n = n - 1 := by omega
      rw [← Nat.add_mod_mod, hsub]
    have h2 : ((i + (m - 1 - k)) + (n - (i + m) % n + k)) % n = (n - 1) % n := by
      have h3 : (i + (m - 1 - k)) + (n - (i + m) % n + k) =
          (i + m) - 1 + (n - (i + m) % n) := by omega
      rw [h3]
      have hdiv := Nat.mod_add_div (i + m) n
      have h4 : (i + m) - 1 + (n - (i + m) % n) = n * ((i + m) / n) + (n - 1) := by omega
      rw [h4, Nat.mul_add_mod]
    have hsum : ((n - 1 - (n - (i + m) % n + k) % n) % n + (n - (i + m) % n + k) % n) % n =
        ((i + (m - 1 - k)) % n + (n - (i + m) % n + k) % n) % n := by
      rw [← Nat.add_mod, ← Nat.add_mod, h1, h2]
    have ha : (n - 1 - (n - (i + m) % n + k) % n) % n < n := Nat.mod_lt _ hn
    have hb : (i + (m - 1 - k)) % n < n := Nat.mod_lt _ hn
    set A := (n - 1 - (n - (i + m) % n + k) % n) % n
    set B := (i + (m - 1 - k)) % n
    set C := (n - (i + m) % n + k) % n
    by_cases hAC : A + C < n <;> by_cases hBC : B + C < n
    · rw [Nat.mod_eq_of_lt hAC, Nat.mod_eq_of_lt hBC] at hsum; omega
    · rw [Nat.mod_eq_of_lt hAC, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hBC] at hsum; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega

lemma facs_revF {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t) (m : ℕ) :
    facs n (revF n f) m = (facs n f m).image List.reverse := by
  ext l
  simp only [Finset.mem_image, mem_facs_iff hn hf, mem_facs_iff hn (revF_periodic n f)]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(cfac (revF n f) j m).reverse, ?_, List.reverse_reverse _⟩
    rw [cfac_reverse_eq hn (revF_periodic n f)]
    refine ⟨n - (j + m) % n, ?_⟩
    rw [cfac_eq_iff]
    intro k _
    simp only [revF]
    have hlt : (n - (j + m) % n + k) % n < n := Nat.mod_lt _ hn
    have hlt2 : n - 1 - (n - (j + m) % n + k) % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    have : n - 1 - (n - 1 - (n - (j + m) % n + k) % n) = (n - (j + m) % n + k) % n := by omega
    rw [this, periodic_mod hn hf]
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨n - (i + m) % n, (cfac_reverse_eq hn hf i m).symm⟩

-- Section B: Fine-Wilf Periodicity Lemma

def HasPeriodOn (f : ℕ → Bool) (a m p : ℕ) : Prop :=
  ∀ i, i + p < m → f (a + i + p) = f (a + i)

lemma hasPeriodOn_mul {f : ℕ → Bool} {a m p : ℕ} (h : HasPeriodOn f a m p) :
    ∀ k i, i + k * p < m → f (a + i + k * p) = f (a + i) := by
  intro k
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    have h1 : a + i + (k + 1) * p = a + (i + k * p) + p := by ring
    rw [h1, h (i + k * p) (by omega), ← Nat.add_assoc]
    exact ih i (by omega)

lemma hasPeriodOn_sub {f : ℕ → Bool} {a m p : ℕ} (h : HasPeriodOn f a m p)
    {b m' : ℕ} (hab : a ≤ b) (hbm : b + m' ≤ a + m) :
    HasPeriodOn f b m' p := by
  intro i hi
  have := h (b - a + i) (by omega)
  have h1 : a + (b - a + i) + p = b + i + p := by omega
  have h2 : a + (b - a + i) = b + i := by omega
  rwa [h1, h2] at this

lemma fine_wilf_aux : ∀ s {f : ℕ → Bool} {a m p q : ℕ},
    p + q ≤ s → 0 < p → 0 < q →
    HasPeriodOn f a m p → HasPeriodOn f a m q →
    p + q - Nat.gcd p q ≤ m →
    HasPeriodOn f a m (Nat.gcd p q) := by
  intro s
  induction s with
  | zero => intro _ _ _ p q hs hp; omega
  | succ s ih =>
    intro f a m p q hs hp hq h1 h2 hm
    have hlt_case : ∀ p q, p + q ≤ s + 1 → 0 < p → 0 < q → p < q →
        HasPeriodOn f a m p → HasPeriodOn f a m q → p + q - Nat.gcd p q ≤ m →
        HasPeriodOn f a m (Nat.gcd p q) := by
      intro p q hs hp hq hlt h1 h2 hm
      set g := Nat.gcd p q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
      have hgdvd_p : g ∣ p := Nat.gcd_dvd_left p q
      have hgdvd_q : g ∣ q := Nat.gcd_dvd_right p q
      have hg_le_sub : g ≤ q - p := by
        rcases hgdvd_p with ⟨kp, hkp⟩
        rcases hgdvd_q with ⟨kq, hkq⟩
        have : kp < kq := by nlinarith
        have : 1 ≤ kq - kp := by omega
        calc g = g * 1 := (Nat.mul_one g).symm
          _ ≤ g * (kq - kp) := Nat.mul_le_mul_left g this
          _ = g * kq - g * kp := Nat.mul_sub_left_distrib g kq kp
          _ = q - p := by rw [← hkp, ← hkq]
      have hgcd_eq : Nat.gcd p (q - p) = g := by
        have : q = (q - p) + p := by omega
        conv_rhs => rw [show g = Nat.gcd p q from rfl, this, Nat.gcd_add_self_right]
      have hsub_p : HasPeriodOn f (a + p) (m - p) p :=
        hasPeriodOn_sub h1 (by omega) (by omega)
      have hsub_qp : HasPeriodOn f (a + p) (m - p) (q - p) := by
        intro i hi
        have hA : f (a + i + q) = f (a + i) := h2 i (by omega)
        have hB : f (a + i + p) = f (a + i) := h1 i (by omega)
        have hC : a + p + i + (q - p) = a + i + q := by omega
        have hD : a + p + i = a + i + p := by omega
        rw [hC, hD, hA, hB]
      have hsub_g : HasPeriodOn f (a + p) (m - p) g := by
        rw [← hgcd_eq]
        apply ih (p := p) (q := q - p) (by omega) hp (by omega) hsub_p hsub_qp
        rw [hgcd_eq]; omega
      have h2p : 2 * p ≤ m := by omega
      intro i hi
      by_cases hip : p ≤ i
      · have := hsub_g (i - p) (by omega)
        have hA : a + p + (i - p) + g = a + i + g := by omega
        have hB : a + p + (i - p) = a + i := by omega
        rwa [hA, hB] at this
      · have h_fi : f (a + i) = f (a + p + i) := by
          have := (h1 i (by omega)).symm
          have hA : a + i + p = a + p + i := by omega
          rwa [hA] at this
        by_cases hig : i + g < p
        · have h_fig : f (a + i + g) = f (a + p + (i + g)) := by
            have := (h1 (i + g) (by omega)).symm
            have hA : a + (i + g) + p = a + p + (i + g) := by omega
            have hB : a + (i + g) = a + i + g := by omega
            rwa [hA, hB] at this
          rw [h_fi, h_fig]
          have := hsub_g i (by omega)
          have hA : a + p + i + g = a + p + (i + g) := by omega
          rwa [hA] at this
        · have hg_le_p : g ≤ p := Nat.le_of_dvd hp hgdvd_p
          obtain ⟨kp, hkp⟩ := hgdvd_p
          have hkp_pos : 1 ≤ kp := by nlinarith
          have hstep := hasPeriodOn_mul hsub_g (kp - 1) (i + g - p) (by
            have : (kp - 1) * g = p - g := by
              rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hkp]
            omega)
          have hA : a + p + (i + g - p) + (kp - 1) * g = a + p + i := by
            have h1' : (kp - 1) * g = p - g := by
              rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hkp]
            omega
          have hB : a + p + (i + g - p) = a + i + g := by omega
          rw [hA, hB] at hstep
          rw [h_fi, hstep]
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact hlt_case p q hs hp hq hlt h1 h2 hm
    · simpa using h1
    · rw [Nat.gcd_comm]
      exact hlt_case q p (by omega) hq hp hgt h2 h1 (by rw [Nat.gcd_comm]; omega)

theorem fine_wilf {f : ℕ → Bool} {a m p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h1 : HasPeriodOn f a m p) (h2 : HasPeriodOn f a m q)
    (hm : p + q - Nat.gcd p q ≤ m) :
    HasPeriodOn f a m (Nat.gcd p q) :=
  fine_wilf_aux (p + q) le_rfl hp hq h1 h2 hm

lemma extend_period_div {f : ℕ → Bool} {a m p g b : ℕ}
    (hp : 0 < p) (hg : 0 < g) (hdvd : g ∣ p)
    (hper : HasPeriodOn f a m p)
    (hb1 : a ≤ b) (hb2 : b + p ≤ a + m)
    (hsub : HasPeriodOn f b p g) :
    HasPeriodOn f a m g := by
  -- Every index x in [a, a + m) has a unique representative in [b, b + p) congruent mod p!
  have hrep : ∀ x, a ≤ x → x < a + m → ∃ y, b ≤ y ∧ y < b + p ∧ f x = f y ∧ x % p = y % p := by
    intro x hx1 hx2
    by_cases hxb : x < b
    · set q := (b - x + p - 1) / p
      have hdiv : p * q + (b - x + p - 1) % p = b - x + p - 1 := Nat.div_add_mod (b - x + p - 1) p
      have hmul : q * p = p * q := Nat.mul_comm q p
      have hmod : (b - x + p - 1) % p < p := Nat.mod_lt (b - x + p - 1) hp
      have hq1 : b ≤ x + q * p := by omega
      have hq2 : x + q * p < b + p := by omega
      refine ⟨x + q * p, hq1, hq2, ?_, by simp [Nat.add_mul_mod_self_right]⟩
      have := hasPeriodOn_mul hper q (x - a) (by omega)
      have h1 : a + (x - a) + q * p = x + q * p := by omega
      have h2 : a + (x - a) = x := by omega
      rw [h1, h2] at this
      exact this.symm
    · set q := (x - b) / p
      have hdiv : p * q + (x - b) % p = x - b := Nat.div_add_mod (x - b) p
      have hmul : q * p = p * q := Nat.mul_comm q p
      have hmod : (x - b) % p < p := Nat.mod_lt (x - b) hp
      have hq1 : b ≤ x - q * p := by omega
      have hq2 : x - q * p < b + p := by omega
      refine ⟨x - q * p, hq1, hq2, ?_, ?_⟩
      · have := hasPeriodOn_mul hper q (x - q * p - a) (by omega)
        have h1 : a + (x - q * p - a) + q * p = x := by omega
        have h2 : a + (x - q * p - a) = x - q * p := by omega
        rw [h1, h2] at this
        exact this
      · have hle : q * p ≤ x := by omega
        have : x = (x - q * p) + q * p := by omega
        conv_lhs => rw [this]
        simp [Nat.add_mul_mod_self_right]
  have hsub_mod : ∀ y₁ y₂, b ≤ y₁ → y₁ < b + p → b ≤ y₂ → y₂ < b + p →
      y₁ % g = y₂ % g → f y₁ = f y₂ := by
    intro y₁ y₂ h1l h1u h2l h2u hmod
    wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
    · exact (this y₂ y₁ h2l h2u h1l h1u hmod.symm (by omega)).symm
    · have hd : g ∣ (y₂ - y₁) := by
        have h1 := Nat.mod_add_div y₁ g
        have h2 := Nat.mod_add_div y₂ g
        refine ⟨y₂ / g - y₁ / g, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      obtain ⟨k, hk⟩ := hd
      have := hasPeriodOn_mul hsub k (y₁ - b) (by rw [Nat.mul_comm]; omega)
      have hA : b + (y₁ - b) + k * g = y₂ := by rw [Nat.mul_comm]; omega
      have hB : b + (y₁ - b) = y₁ := by omega
      rw [hA, hB] at this
      exact this.symm
  intro i hi
  obtain ⟨y₁, h1l, h1u, hf1, hm1⟩ := hrep (a + i) (by omega) (by omega)
  obtain ⟨y₂, h2l, h2u, hf2, hm2⟩ := hrep (a + i + g) (by omega) (by omega)
  rw [hf1, hf2]
  apply hsub_mod y₂ y₁ h2l h2u h1l h1u
  have hgm1 : (a + i) % g = y₁ % g := by
    rw [← Nat.mod_mod_of_dvd (a + i) hdvd, hm1, Nat.mod_mod_of_dvd y₁ hdvd]
  have hgm2 : (a + i + g) % g = y₂ % g := by
    rw [← Nat.mod_mod_of_dvd (a + i + g) hdvd, hm2, Nat.mod_mod_of_dvd y₂ hdvd]
  rw [← hgm1, ← hgm2, Nat.add_mod_right]

lemma union_period {f : ℕ → Bool} {a m₁ b m₂ g : ℕ}
    (h1 : HasPeriodOn f a m₁ g) (h2 : HasPeriodOn f b m₂ g)
    (hab : a ≤ b) (hov : b + g ≤ a + m₁) (hbm : a + m₁ ≤ b + m₂) :
    HasPeriodOn f a (b + m₂ - a) g := by
  intro i hi
  by_cases h : a + i + g < a + m₁
  · exact h1 i (by omega)
  · have hbi : b ≤ a + i := by omega
    have := h2 (a + i - b) (by omega)
    have hA : b + (a + i - b) + g = a + i + g := by omega
    have hB : b + (a + i - b) = a + i := by omega
    rwa [hA, hB] at this

lemma periodic_agree_eq {f g : ℕ → Bool} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ t, f (t + p) = f t) (hg : ∀ t, g (t + q) = g t)
    (hagree : ∀ t < p + q - Nat.gcd p q, f t = g t) :
    ∀ t, f t = g t := by
  set M := p + q - Nat.gcd p q
  set d := Nat.gcd p q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hfp : HasPeriodOn f 0 M p := by
    intro i hi; simp [hf]
  have hfq : HasPeriodOn f 0 M q := by
    intro i hi
    simp only [Nat.zero_add]
    rw [hagree (i + q) (by omega), hagree i (by omega), hg]
  have hfd : HasPeriodOn f 0 M d := fine_wilf hp hq hfp hfq le_rfl
  have hfp_all : HasPeriodOn f 0 (M + p + q) p := by intro i _; simp [hf]
  have hfd_all : ∀ t, f (t + d) = f t := by
    intro t
    have h1 := extend_period_div hp hd (Nat.gcd_dvd_left p q)
      (a := 0) (m := t + d + M + p + 1) (b := 0)
      (by intro i _; simp [hf]) (le_refl 0)
      (by have : d ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q); omega)
      (hasPeriodOn_sub hfd (le_refl 0) (by
        have : d ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q); omega))
    simpa using h1 t (by omega)
  have hgd_all : ∀ t, g (t + d) = g t := by
    intro t
    have hgd : HasPeriodOn g 0 M d := by
      intro i hi
      simp only [Nat.zero_add]
      rw [← hagree (i + d) (by omega), ← hagree i (by omega)]
      simpa using hfd i hi
    have h1 := extend_period_div hq hd (Nat.gcd_dvd_right p q)
      (a := 0) (m := t + d + M + q + 1) (b := 0)
      (by intro i _; simp [hg]) (le_refl 0)
      (by have : d ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q); omega)
      (hasPeriodOn_sub hgd (le_refl 0) (by
        have : d ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q); omega))
    simpa using h1 t (by omega)
  intro t
  rw [← periodic_mod hd hfd_all t, ← periodic_mod hd hgd_all t]
  apply hagree
  have h1 : t % d < d := Nat.mod_lt t hd
  have h2 : d ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have h3 : d ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  omega

-- Section C: Droubay-Justin-Pirillo linear palindrome bound

def linPals (u : List Bool) : Finset (List Bool) :=
  ((Finset.range u.length ×ˢ Finset.Icc 1 u.length).filter
    fun p => p.1 + p.2 ≤ u.length).image
    (fun p => (u.drop p.1).take p.2) |>.filter fun l => l = l.reverse

lemma mem_linPals_iff {u l : List Bool} :
    l ∈ linPals u ↔ (∃ i m, 1 ≤ m ∧ i + m ≤ u.length ∧ (u.drop i).take m = l) ∧ l = l.reverse := by
  simp only [linPals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨⟨i, m, ⟨⟨_, hm1, _⟩, him⟩, rfl⟩, hrev⟩
    exact ⟨⟨i, m, hm1, him, rfl⟩, hrev⟩
  · rintro ⟨⟨i, m, hm1, him, rfl⟩, hrev⟩
    exact ⟨⟨i, m, ⟨⟨by omega, hm1, by omega⟩, him⟩, rfl⟩, hrev⟩

lemma linPals_append_card (u : List Bool) (c : Bool) :
    (linPals (u ++ [c])).card ≤ (linPals u).card + 1 := by
  -- Any palindrome in u ++ [c] not in u must be a suffix of u ++ [c].
  -- Let S be the set of new palindromes (those in linPals (u ++ [c]) \ linPals u).
  set S := linPals (u ++ [c]) \ linPals u
  have hsub : linPals (u ++ [c]) ⊆ linPals u ∪ S := by
    intro x hx
    by_cases hx' : x ∈ linPals u
    · exact Finset.mem_union_left _ hx'
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)
  have hS_le : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    have hp1 := (Finset.mem_sdiff.1 hp).1
    have hp2 := (Finset.mem_sdiff.1 hp).2
    have hq1 := (Finset.mem_sdiff.1 hq).1
    have hq2 := (Finset.mem_sdiff.1 hq).2
    rcases (mem_linPals_iff.1 hp1) with ⟨⟨ip, mp, hmp1, hmp2, rfl⟩, hprev⟩
    rcases (mem_linPals_iff.1 hq1) with ⟨⟨iq, mq, hmq1, hmq2, rfl⟩, hqrev⟩
    simp only [List.length_append, List.length_singleton] at hmp2 hmq2
    have hip_eq : ip + mp = u.length + 1 := by
      by_contra hne
      have hle : ip + mp ≤ u.length := by omega
      apply hp2
      rw [mem_linPals_iff]
      refine ⟨⟨ip, mp, hmp1, hle, ?_⟩, hprev⟩
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro k hk1 hk2
        simp only [List.getElem_take, List.getElem_drop]
        rw [List.getElem_append_left (by simp [List.length_take, List.length_drop] at hk1; omega)]
    have hiq_eq : iq + mq = u.length + 1 := by
      by_contra hne
      have hle : iq + mq ≤ u.length := by omega
      apply hq2
      rw [mem_linPals_iff]
      refine ⟨⟨iq, mq, hmq1, hle, ?_⟩, hqrev⟩
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro k hk1 hk2
        simp only [List.getElem_take, List.getElem_drop]
        rw [List.getElem_append_left (by simp [List.length_take, List.length_drop] at hk1; omega)]
    have hlt_absurd : ∀ ip mp iq mq, 1 ≤ mp → 1 ≤ mq →
        ip + mp = u.length + 1 → iq + mq = u.length + 1 → mq < mp →
        ((u ++ [c]).drop ip).take mp = (((u ++ [c]).drop ip).take mp).reverse →
        ((u ++ [c]).drop iq).take mq = (((u ++ [c]).drop iq).take mq).reverse →
        ((u ++ [c]).drop iq).take mq ∈ linPals u := by
      intro ip mp iq mq hmp1 hmq1 hip_eq hiq_eq hlt hprev hqrev
      rw [mem_linPals_iff]
      refine ⟨⟨ip, mq, hmq1, by omega, ?_⟩, hqrev⟩
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro k hk1 hk2
        simp only [List.length_take, List.length_drop] at hk1
        have hkm : k < mq := by omega
        have h1 : ((u.drop ip).take mq)[k]'(by simp [List.length_take, List.length_drop]; omega) =
            (u ++ [c])[ip + k]'(by simp; omega) := by
          simp only [List.getElem_take, List.getElem_drop]
          rw [List.getElem_append_left (by omega)]
        rw [h1]
        have hplen : (((u ++ [c]).drop ip).take mp).length = mp := by
          simp [List.length_take, List.length_drop]; omega
        have hp_eq : (u ++ [c])[ip + k]'(by simp; omega) =
            (u ++ [c])[ip + (mp - 1 - k)]'(by simp; omega) := by
          have hget := congrArg (fun l => l[k]?) hprev
          rw [List.getElem?_eq_getElem (by omega : k < (((u ++ [c]).drop ip).take mp).length),
              List.getElem?_eq_getElem (by simp [hplen]; omega : k < (((u ++ [c]).drop ip).take mp).reverse.length),
              List.getElem_reverse] at hget
          simp only [Option.some.injEq, hplen, List.getElem_take, List.getElem_drop] at hget
          exact hget
        have hqlen : (((u ++ [c]).drop iq).take mq).length = mq := by
          simp [List.length_take, List.length_drop]; omega
        have hq_eq : (u ++ [c])[iq + (mq - 1 - k)]'(by simp; omega) =
            (u ++ [c])[iq + k]'(by simp; omega) := by
          have hget := congrArg (fun l => l[mq - 1 - k]?) hqrev
          rw [List.getElem?_eq_getElem (by omega : mq - 1 - k < (((u ++ [c]).drop iq).take mq).length),
              List.getElem?_eq_getElem (by simp [hqlen]; omega : mq - 1 - k < (((u ++ [c]).drop iq).take mq).reverse.length),
              List.getElem_reverse] at hget
          simp only [Option.some.injEq, hqlen, List.getElem_take, List.getElem_drop] at hget
          have hsub : mq - 1 - (mq - 1 - k) = k := by omega
          simpa [hsub] using hget
        have hidx : ip + (mp - 1 - k) = iq + (mq - 1 - k) := by omega
        simp only [List.getElem_take, List.getElem_drop]
        calc (u ++ [c])[ip + k]'(by simp; omega)
            = (u ++ [c])[ip + (mp - 1 - k)]'(by simp; omega) := hp_eq
          _ = (u ++ [c])[iq + (mq - 1 - k)]'(by simp; omega) := by congr 1
          _ = (u ++ [c])[iq + k]'(by simp; omega) := hq_eq
    rcases lt_trichotomy mq mp with hlt | hlen | hgt
    · exact absurd (hlt_absurd ip mp iq mq hmp1 hmq1 hip_eq hiq_eq hlt hprev hqrev) hq2
    · have : ip = iq := by omega
      subst this; subst hlen; rfl
    · exact absurd (hlt_absurd iq mq ip mp hmq1 hmp1 hiq_eq hip_eq hgt hqrev hprev) hp2
  calc (linPals (u ++ [c])).card
      ≤ (linPals u ∪ S).card := Finset.card_le_card hsub
    _ ≤ (linPals u).card + S.card := Finset.card_union_le _ _
    _ ≤ (linPals u).card + 1 := Nat.add_le_add_left hS_le _

theorem linPals_card_le (u : List Bool) : (linPals u).card ≤ u.length := by
  induction u using List.reverseRecOn with
  | nil =>
    have : linPals [] = ∅ := by
      ext l; simp [mem_linPals_iff]
    simp [this]
  | append_singleton u c ih =>
    calc (linPals (u ++ [c])).card
        ≤ (linPals u).card + 1 := linPals_append_card u c
      _ ≤ u.length + 1 := Nat.add_le_add_right ih 1
      _ = (u ++ [c]).length := by simp

-- Section D: Non-primitive bound <= 3n/2

def IsPrimitive (n : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ d, 0 < d → d < n → ∃ t, f (t + d) ≠ f t

lemma cpals_le_of_not_primitive {n : ℕ} (hn : 0 < n) {f : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hnp : ¬ IsPrimitive n f) :
    (cpals n f).card ≤ 3 * n / 2 := by
  simp only [IsPrimitive, not_forall, not_exists, not_not] at hnp
  rcases hnp with ⟨d, hd0, hdn, hfd⟩
  set g := Nat.gcd d n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hd0
  have hgdvd : g ∣ n := Nat.gcd_dvd_right d n
  have hglt : g < n := lt_of_le_of_lt (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d n)) hdn
  have h2g : 2 * g ≤ n := by
    obtain ⟨k, hk⟩ := hgdvd
    have hk2 : 2 ≤ k := by
      by_contra h
      interval_cases k <;> omega
    nlinarith
  have hfg : ∀ t, f (t + g) = f t := by
    intro t
    have := periodic_agree_eq hd0 hn hfd hf (fun s _ => rfl)
    -- Wait, apply fine_wilf directly on [0, t + d + n + 1)
    have h1 : HasPeriodOn f 0 (t + d + n + 1) d := by intro i _; simp [hfd]
    have h2 : HasPeriodOn f 0 (t + d + n + 1) n := by intro i _; simp [hf]
    have h3 := fine_wilf hd0 hn h1 h2 (by omega)
    simpa using h3 t (by omega)
  have hsub : cpals n f ⊆ linPals (cfac f 0 (n + g)) := by
    intro l hl
    simp only [cpals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc, Prod.exists] at hl
    rcases hl with ⟨⟨i, m, ⟨_, hm1, hmn⟩, rfl⟩, hrev⟩
    rw [mem_linPals_iff]
    refine ⟨⟨i % g, m, hm1, ?_, ?_⟩, hrev⟩
    · simp only [cfac_length]
      have := Nat.mod_lt i hg0
      omega
    · rw [cfac_drop, cfac_take]
      · simp only [Nat.zero_add]
        exact cfac_mod hg0 hfg i m
      · have := Nat.mod_lt i hg0; omega
      · have := Nat.mod_lt i hg0; omega
  calc (cpals n f).card
      ≤ (linPals (cfac f 0 (n + g))).card := Finset.card_le_card hsub
    _ ≤ (cfac f 0 (n + g)).length := linPals_card_le _
    _ = n + g := cfac_length _ _ _
    _ ≤ 3 * n / 2 := by omega

-- Section E: Conjugate-to-reverse (double palindrome) bound <= 3n/2

lemma cpals_le_of_conj_rev {n : ℕ} (hn : 0 < n) {f : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hconj : ∃ s, ∀ t, revF n f t = f (t + s)) :
    (cpals n f).card ≤ 3 * n / 2 := by
  by_cases hprim : IsPrimitive n f
  · rcases hconj with ⟨s₀, hs₀⟩
    set s := s₀ % n
    have hs_lt : s < n := Nat.mod_lt s₀ hn
    have hs : ∀ t, revF n f t = f (t + s) := by
      intro t
      rw [hs₀ t]
      apply periodic_of_mod_eq hn hf
      simp [s, Nat.add_mod]
    -- u = cfac f 0 s, v = cfac f s (n - s) are both palindromes!
    have hu_pal : ∀ j < s, f (s - 1 - j) = f j := by
      intro j hj
      have h1 := hs (n - s + j)
      simp only [revF] at h1
      have hlt : n - s + j < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      have hA : n - 1 - (n - s + j) = s - 1 - j := by omega
      have hB : n - s + j + s = j + n := by omega
      rw [hA, hB, hf] at h1
      exact h1
    have hv_pal : ∀ j < n - s, f (n - 1 - j) = f (s + j) := by
      intro j hj
      have h1 := hs j
      simp only [revF] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      have hA : j + s = s + j := by omega
      rwa [hA] at h1
    -- Define two families of palindromes in w^2 = cfac f 0 (2*n) of length > n!
    -- Family P (for 0 <= i < (s + 1) / 2): cfac f i (2*(s - i) + (n - s)) = cfac f i (n + s - 2*i)
    -- Family Q (for 0 <= j < (n - s + 1) / 2): cfac f (s + j) (n + (n - s) - 2*j) = cfac f (s + j) (2*n - s - 2*j)
    set a := (s + 1) / 2
    set b := (n - s + 1) / 2
    let P : ℕ → List Bool := fun i => cfac f i (n + s - 2 * i)
    let Q : ℕ → List Bool := fun j => cfac f (s + j) (2 * n - s - 2 * j)
    have hP_len : ∀ i < a, (P i).length = n + s - 2 * i := fun i _ => cfac_length _ _ _
    have hQ_len : ∀ j < b, (Q j).length = 2 * n - s - 2 * j := fun j _ => cfac_length _ _ _
    have hP_gt : ∀ i < a, n < (P i).length := by
      intro i hi; rw [hP_len i hi]; omega
    have hQ_gt : ∀ j < b, n < (Q j).length := by
      intro j hj; rw [hQ_len j hj]; omega
    have hP_in : ∀ i < a, P i ∈ linPals (cfac f 0 (2 * n)) := by
      intro i hi
      rw [mem_linPals_iff]
      refine ⟨⟨i, n + s - 2 * i, by omega, by simp [cfac_length]; omega, ?_⟩, ?_⟩
      · rw [cfac_drop _ _ _ _ (by omega), cfac_take _ _ _ _ (by omega)]
        simp only [P, Nat.zero_add]
      · apply List.ext_getElem
        · simp [P, cfac]
        · intro k hk1 hk2
          simp only [P, cfac_length] at hk1
          rw [List.getElem_reverse, cfac_getElem, cfac_getElem]
          -- Show f (i + k) = f (i + (n + s - 2 * i - 1 - k))
          have hlen_p : (P i).length = n + s - 2 * i := cfac_length _ _ _
          rw [hlen_p]
          by_cases hkA : i + k < s
          · have h1 := hu_pal (i + k) hkA
            have h2 : i + (n + s - 2 * i - 1 - k) = (s - 1 - (i + k)) + n := by omega
            rw [h2, hf, h1]
          · by_cases hkB : i + k < n
            · have h1 := hv_pal (i + k - s) (by omega)
              have h2 : i + (n + s - 2 * i - 1 - k) = n - 1 - (i + k - s) := by omega
              have h3 : s + (i + k - s) = i + k := by omega
              rw [h2, h1, h3]
            · have h1 := hu_pal (i + k - n) (by omega)
              have h2 : i + (n + s - 2 * i - 1 - k) = s - 1 - (i + k - n) := by omega
              have h3 : i + k = (i + k - n) + n := by omega
              rw [h2, h1]; conv_lhs => rw [h3]
              rw [hf]
    have hQ_in : ∀ j < b, Q j ∈ linPals (cfac f 0 (2 * n)) := by
      intro j hj
      rw [mem_linPals_iff]
      refine ⟨⟨s + j, 2 * n - s - 2 * j, by omega, by simp [cfac_length]; omega, ?_⟩, ?_⟩
      · rw [cfac_drop _ _ _ _ (by omega), cfac_take _ _ _ _ (by omega)]
        simp only [Q, Nat.zero_add]
      · apply List.ext_getElem
        · simp [Q, cfac]
        · intro k hk1 hk2
          simp only [Q, cfac_length] at hk1
          rw [List.getElem_reverse, cfac_getElem, cfac_getElem]
          have hlen_q : (Q j).length = 2 * n - s - 2 * j := cfac_length _ _ _
          rw [hlen_q]
          -- Show f (s + j + k) = f (s + j + (2*n - s - 2*j - 1 - k))
          by_cases hkA : s + j + k < n
          · have h1 := hv_pal (j + k) (by omega)
            have h2 : s + j + (2 * n - s - 2 * j - 1 - k) = (n - 1 - (j + k)) + n := by omega
            have h3 : s + (j + k) = s + j + k := by omega
            rw [h2, hf, h1, h3]
          · by_cases hkB : s + j + k < n + s
            · have h1 := hu_pal (s + j + k - n) (by omega)
              have h2 : s + j + (2 * n - s - 2 * j - 1 - k) = (s - 1 - (s + j + k - n)) + n := by omega
              have h3 : s + j + k = (s + j + k - n) + n := by omega
              rw [h2, hf, h1]; conv_lhs => rw [h3]
              rw [hf]
            · have h1 := hv_pal (s + j + k - n - s) (by omega)
              have h2 : s + j + (2 * n - s - 2 * j - 1 - k) = n - 1 - (s + j + k - n - s) := by omega
              have h3 : s + j + k = (s + (s + j + k - n - s)) + n := by omega
              rw [h2, h1]; conv_lhs => rw [h3]
              rw [hf]
    have hP_inj : Set.InjOn P (Finset.range a) := by
      intro i₁ h1 i₂ h2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
      have := congrArg List.length heq
      rw [hP_len i₁ h1, hP_len i₂ h2] at this
      omega
    have hQ_inj : Set.InjOn Q (Finset.range b) := by
      intro j₁ h1 j₂ h2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
      have := congrArg List.length heq
      rw [hQ_len j₁ h1, hQ_len j₂ h2] at this
      omega
    have hPQ_disj : Disjoint ((Finset.range a).image P) ((Finset.range b).image Q) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h1 with ⟨i, hi, rfl⟩
      rcases h2 with ⟨j, hj, heq⟩
      -- P i = Q j implies lengths equal => 2*j - 2*i = n - 2*s => (s + j) - i = n/2!
      have hlen := congrArg List.length heq
      rw [hP_len i hi, hQ_len j hj] at hlen
      have hlen_ge : n ≤ 2 * n - s - 2 * j := by omega
      have hdiff : (s + j) - i = n / 2 ∧ 2 * (n / 2) = n := by omega
      -- Since P i = Q j has length >= n, their length-n prefixes agree, giving period n/2!
      have hper : ∀ t, f (t + n / 2) = f t := by
        intro t
        have htake : cfac f (s + j) n = cfac f i n := by
          have := congrArg (List.take n) heq
          simpa [P, Q, cfac_take, hlen_ge, show n ≤ n + s - 2 * i by omega] using this
        rw [cfac_eq_iff] at htake
        set r := (t + n - i % n) % n
        have hr : r < n := Nat.mod_lt _ hn
        have hstep := htake r hr
        have hA : f (s + j + r) = f (t + n / 2) := by
          apply periodic_of_mod_eq hn hf
          have h1 : s + j = i + n / 2 := by omega
          rw [h1]
          have : (i + n / 2 + r) % n = ((i % n + r) % n + n / 2) % n := by
            have hcomm : i + n / 2 + r = i + r + n / 2 := by omega
            rw [hcomm, Nat.add_mod, Nat.add_mod i r]
            simp [Nat.add_mod]
          rw [this]
          have h2 : (i % n + r) % n = t % n := by
            have h3 : (i % n + (t + n - i % n)) % n = t % n := by
              have : i % n + (t + n - i % n) = t + n := by
                have := Nat.mod_lt i hn; omega
              rw [this, Nat.add_mod_right]
            simpa [r, Nat.add_mod] using h3
          rw [h2, Nat.mod_add_mod]
        have hB : f (i + r) = f t := by
          apply periodic_of_mod_eq hn hf
          have h2 : (i % n + r) % n = t % n := by
            have h3 : (i % n + (t + n - i % n)) % n = t % n := by
              have : i % n + (t + n - i % n) = t + n := by
                have := Nat.mod_lt i hn; omega
              rw [this, Nat.add_mod_right]
            simpa [r, Nat.add_mod] using h3
          simpa [Nat.add_mod] using h2
        rw [← hA, ← hB, hstep]
      have hnd2_pos : 0 < n / 2 := by omega
      have hnd2_lt : n / 2 < n := by omega
      rcases hprim (n / 2) hnd2_pos hnd2_lt with ⟨t, ht⟩
      exact ht (hper t)
    set E_big := (Finset.range a).image P ∪ (Finset.range b).image Q
    have hbig_card : E_big.card = a + b := by
      rw [Finset.card_union_of_disjoint hPQ_disj,
          Finset.card_image_of_injOn hP_inj, Finset.card_image_of_injOn hQ_inj,
          Finset.card_range, Finset.card_range]
    have hcpals_sub : cpals n f ⊆ linPals (cfac f 0 (2 * n)) := by
      intro l hl
      simp only [cpals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc, Prod.exists] at hl
      rcases hl with ⟨⟨i, m, ⟨hi, hm1, hmn⟩, rfl⟩, hrev⟩
      rw [mem_linPals_iff]
      refine ⟨⟨i, m, hm1, by simp [cfac_length]; omega, ?_⟩, hrev⟩
      rw [cfac_drop _ _ _ _ (by omega), cfac_take _ _ _ _ (by omega)]
      simp only [Nat.zero_add]
    have hbig_sub : E_big ⊆ linPals (cfac f 0 (2 * n)) := by
      intro l hl
      rcases Finset.mem_union.1 hl with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨i, hi, rfl⟩
        exact hP_in i (Finset.mem_range.1 hi)
      · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
        exact hQ_in j (Finset.mem_range.1 hj)
    have hdisj_big : Disjoint (cpals n f) E_big := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      have hlen1 : l.length ≤ n := by
        simp only [cpals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_range, Finset.mem_Icc, Prod.exists] at hl1
        rcases hl1 with ⟨⟨i, m, ⟨_, _, hmn⟩, rfl⟩, _⟩
        rw [cfac_length]; exact hmn
      have hlen2 : n < l.length := by
        rcases Finset.mem_union.1 hl2 with h1 | h2
        · rcases Finset.mem_image.1 h1 with ⟨i, hi, rfl⟩
          exact hP_gt i (Finset.mem_range.1 hi)
        · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
          exact hQ_gt j (Finset.mem_range.1 hj)
      omega
    have hunion : (cpals n f).card + E_big.card ≤ 2 * n := by
      calc (cpals n f).card + E_big.card
          = (cpals n f ∪ E_big).card := (Finset.card_union_of_disjoint hdisj_big).symm
        _ ≤ (linPals (cfac f 0 (2 * n))).card :=
            Finset.card_le_card (Finset.union_subset hcpals_sub hbig_sub)
        _ ≤ (cfac f 0 (2 * n)).length := linPals_card_le _
        _ = 2 * n := cfac_length _ _ _
    rw [hbig_card] at hunion
    omega
  · exact cpals_le_of_not_primitive hn hf hprim

-- Section F: Reflective Rauzy graph & non-bridge bound

def rclass (l : List Bool) : Finset (List Bool) := {l, l.reverse}

lemma rclass_reverse (l : List Bool) : rclass l.reverse = rclass l := by
  simp [rclass, Finset.pair_comm]

lemma rclass_eq_iff (l₁ l₂ : List Bool) :
    rclass l₁ = rclass l₂ ↔ l₁ = l₂ ∨ l₁ = l₂.reverse := by
  simp only [rclass]
  constructor
  · intro h
    have : l₁ ∈ ({l₂, l₂.reverse} : Finset (List Bool)) := by
      rw [← h]; simp
    simpa using this
  · rintro (rfl | rfl)
    · rfl
    · simp [Finset.pair_comm]

lemma rclass_take_drop_reverse {y : List Bool} {k : ℕ} (hlen : y.length = k + 1) :
    rclass (y.reverse.take k) = rclass (y.drop 1) ∧
    rclass (y.reverse.drop 1) = rclass (y.take k) := by
  have h1 : y.reverse.take k = (y.drop 1).reverse := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.length_take, List.length_reverse, hlen] at hi1
      rw [List.getElem_take, List.getElem_reverse, List.getElem_reverse, List.getElem_drop]
      congr 1; simp [hlen]; omega
  have h2 : y.reverse.drop 1 = (y.take k).reverse := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.length_drop, List.length_reverse, hlen] at hi1
      rw [List.getElem_drop, List.getElem_reverse, List.getElem_reverse, List.getElem_take]
      congr 1; simp [hlen]; omega
  rw [h1, h2, rclass_reverse, rclass_reverse]
  exact ⟨rfl, rfl⟩

lemma pal_iff_rclass_take_drop {y : List Bool} {k : ℕ} (hlen : y.length = k + 1) :
    y = y.reverse ↔ rclass (y.take k) = rclass (y.drop 1) := by
  rw [rclass_eq_iff]
  constructor
  · intro h
    right
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.length_take, hlen] at hi1
      rw [List.getElem_take, List.getElem_reverse, List.getElem_drop]
      have hy : y[i]'(by omega) = y[k - i]'(by omega) := by
        have hget := congrArg (fun l => l[i]?) h
        rw [List.getElem?_eq_getElem (by omega : i < y.length),
            List.getElem?_eq_getElem (by simp [hlen]; omega : i < y.reverse.length),
            List.getElem_reverse] at hget
        simp only [Option.some.injEq, hlen] at hget
        simpa [show k + 1 - 1 - i = k - i by omega] using hget
      rw [hy]
      congr 1; simp [hlen]; omega
  · rintro (h | h)
    · -- y.take k = y.drop 1 => all elements equal => palindrome!
      have hconst : ∀ i (hi : i < y.length), y[i] = y[0]'(by omega) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have hstep := congrArg (fun l => l[i]?) h
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            List.getElem?_eq_getElem (by omega : i < y.length),
            List.getElem?_eq_getElem (by omega : 1 + i < y.length)] at hstep
          simp only [Option.some.injEq] at hstep
          have hstep' : y[i + 1]'(by omega) = y[i]'(by omega) := by
            simpa [Nat.add_comm] using hstep.symm
          rw [hstep', ih (by omega)]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_reverse, hconst i hi1, hconst (y.length - 1 - i) (by omega)]
    · -- y.take k = (y.drop 1).reverse => palindrome!
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_reverse]
        by_cases hik : i < k
        · have hstep := congrArg (fun l => l[i]?) h
          rw [List.getElem?_take_of_lt hik,
            List.getElem?_eq_getElem (by simp [hlen]; omega : i < (y.drop 1).reverse.length),
            List.getElem_reverse, List.getElem_drop,
            List.getElem?_eq_getElem (by omega : i < y.length)] at hstep
          simp only [Option.some.injEq, List.length_drop, hlen] at hstep
          rw [hstep]
          congr 1; omega
        · have hik0 : i = k := by omega
          by_cases hk0 : k = 0
          · congr 1; omega
          · have hstep := congrArg (fun l => l[0]?) h
            rw [List.getElem?_take_of_lt (by omega),
              List.getElem?_eq_getElem (by simp [hlen]; omega : 0 < (y.drop 1).reverse.length),
              List.getElem_reverse, List.getElem_drop,
              List.getElem?_eq_getElem (by omega : 0 < y.length)] at hstep
            simp only [Option.some.injEq, List.length_drop, hlen] at hstep
            have hidx1 : 1 + (k + 1 - 1 - 1 - 0) = i := by omega
            have hidx2 : y.length - 1 - i = 0 := by omega
            have hLHS : y[i] = y[1 + (k + 1 - 1 - 1 - 0)]'(by omega) := by congr 1; omega
            have hRHS : y[y.length - 1 - i]'(by omega) = y[0]'(by omega) := by congr 1
            rw [hLHS, hRHS, hstep]

-- General connected graph inequality: V.card <= E.card + 1
section GraphBound

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Adj (ep : β → Sym2 α) (E : Finset β) (u v : α) : Prop :=
  ∃ e ∈ E, ep e = s(u, v)

def Reach (ep : β → Sym2 α) (E : Finset β) (u v : α) : Prop :=
  Relation.ReflTransGen (Adj ep E) u v

lemma adj_symm {ep : β → Sym2 α} {E : Finset β} {u v : α} (h : Adj ep E u v) :
    Adj ep E v u := by
  rcases h with ⟨e, he, hep⟩
  exact ⟨e, he, by rwa [Sym2.eq_swap]⟩

lemma reach_symm {ep : β → Sym2 α} {E : Finset β} {u v : α} (h : Reach ep E u v) :
    Reach ep E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm hab) ih

lemma reach_mono {ep : β → Sym2 α} {E₁ E₂ : Finset β} (hsub : E₁ ⊆ E₂) {u v : α}
    (h : Reach ep E₁ u v) : Reach ep E₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rcases hab with ⟨e, he, hep⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hep⟩

open Classical in
lemma card_le_edges_add_comps (V : Finset α) (ep : β → Sym2 α) (E : Finset β) :
    V.card ≤ E.card + (V.image (fun u => V.filter (fun v => Reach ep E u v))).card := by
  induction E using Finset.induction_on with
  | empty =>
    have hinj : Set.InjOn (fun u => V.filter (fun v => Reach ep ∅ u v)) V := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have h1 : u₁ ∈ V.filter (fun v => Reach ep ∅ u₁ v) :=
        Finset.mem_filter.2 ⟨hu₁, Relation.ReflTransGen.refl⟩
      rw [heq] at h1
      have hreach := (Finset.mem_filter.1 h1).2
      cases hreach with
      | refl => rfl
      | tail _ hab => rcases hab with ⟨_, he, _⟩; exact absurd he (Finset.notMem_empty _)
    rw [Finset.card_empty, Nat.zero_add, Finset.card_image_of_injOn hinj]
  | @insert e E he ih =>
    rw [Finset.card_insert_of_notMem he]
    set C := fun (F : Finset β) (u : α) => V.filter (fun v => Reach ep F u v)
    rcases Sym2.mk_surjective (ep e) with ⟨⟨x, y⟩, hxy⟩
    change s(x, y) = ep e at hxy
    -- Every component of E either stays equal in (insert e E), or equals C E x or C E y!
    -- More directly: for u ∈ V, C (insert e E) u = C E u unless Reach E u x or Reach E u y,
    -- in which case C (insert e E) u = C (insert e E) x!
    have hreach_or : ∀ u v, Reach ep (insert e E) u v →
        Reach ep E u v ∨
        (Reach ep E u x ∧ Reach ep E y v) ∨
        (Reach ep E u y ∧ Reach ep E x v) ∨
        (Reach ep E u x ∧ Reach ep E x v) ∨
        (Reach ep E u y ∧ Reach ep E y v) := by
      intro u v h
      induction h with
      | refl => left; exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih2 =>
        rcases hbc with ⟨e', he', hep'⟩
        rcases Finset.mem_insert.1 he' with rfl | heE
        · rw [← hxy, Sym2.eq_iff] at hep'
          rcases hep' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih2 with h0 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · right; left; exact ⟨h0, Relation.ReflTransGen.refl⟩
            · right; left; exact ⟨h1, Relation.ReflTransGen.refl⟩
            · right; right; right; right; exact ⟨h1, Relation.ReflTransGen.refl⟩
            · right; left; exact ⟨h1, Relation.ReflTransGen.refl⟩
            · right; right; right; right; exact ⟨h1, Relation.ReflTransGen.refl⟩
          · rcases ih2 with h0 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · right; right; left; exact ⟨h0, Relation.ReflTransGen.refl⟩
            · right; right; right; left; exact ⟨h1, Relation.ReflTransGen.refl⟩
            · right; right; left; exact ⟨h1, Relation.ReflTransGen.refl⟩
            · right; right; right; left; exact ⟨h1, Relation.ReflTransGen.refl⟩
            · right; right; left; exact ⟨h1, Relation.ReflTransGen.refl⟩
        · have step : Adj ep E b c := ⟨e', heE, hep'⟩
          rcases ih2 with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact Relation.ReflTransGen.tail h0 step
          · right; left; exact ⟨h1, Relation.ReflTransGen.tail h2 step⟩
          · right; right; left; exact ⟨h1, Relation.ReflTransGen.tail h2 step⟩
          · right; right; right; left; exact ⟨h1, Relation.ReflTransGen.tail h2 step⟩
          · right; right; right; right; exact ⟨h1, Relation.ReflTransGen.tail h2 step⟩
    have hC_eq : ∀ u, ¬ Reach ep E u x → ¬ Reach ep E u y → C (insert e E) u = C E u := by
      intro u hux huy
      ext v
      simp only [C, Finset.mem_filter]
      constructor
      · rintro ⟨hv, h⟩
        refine ⟨hv, ?_⟩
        rcases hreach_or u v h with h0 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h0
        · exact absurd h1 hux
        · exact absurd h1 huy
        · exact absurd h1 hux
        · exact absurd h1 huy
      · rintro ⟨hv, h⟩
        exact ⟨hv, reach_mono (Finset.subset_insert e E) h⟩
    have hCx : ∀ u, Reach ep E u x → C (insert e E) u = C (insert e E) x := by
      intro u hux
      ext v; simp only [C, Finset.mem_filter]
      have hux' := reach_mono (Finset.subset_insert e E) hux
      exact ⟨fun ⟨hv, h⟩ => ⟨hv, Relation.ReflTransGen.trans (reach_symm hux') h⟩,
             fun ⟨hv, h⟩ => ⟨hv, Relation.ReflTransGen.trans hux' h⟩⟩
    have hCy : ∀ u, Reach ep E u y → C (insert e E) u = C (insert e E) x := by
      intro u huy
      have hxy' : Reach ep (insert e E) x y :=
        Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e E, hxy.symm⟩
      have huy' := Relation.ReflTransGen.trans (reach_mono (Finset.subset_insert e E) huy) (reach_symm hxy')
      ext v; simp only [C, Finset.mem_filter]
      exact ⟨fun ⟨hv, h⟩ => ⟨hv, Relation.ReflTransGen.trans (reach_symm huy') h⟩,
             fun ⟨hv, h⟩ => ⟨hv, Relation.ReflTransGen.trans huy' h⟩⟩
    have hcomps : (V.image (C E)).card ≤ (V.image (C (insert e E))).card + 1 := by
      -- Map every component of E to the corresponding component of (insert e E):
      -- only C E x and C E y can collide!
      set A := V.image (C E)
      set B := V.image (C (insert e E))
      -- Every element of A \ {C E y} maps injectively into B (Wait: even simpler, A \ {C E y} ⊆ B ∪ {C E x}!)
      -- Actually: map S ∈ A to (if S = C E x ∨ S = C E y then C (insert e E) x else S).
      -- Even simpler: (A.erase (C E x)).erase (C E y) ⊆ B!
      -- Wait: if A has both C E x and C E y, then C (insert e E) x ∈ B too!
      have hsub1 : ∀ u ∈ V, C E u ≠ C E x → C E u ≠ C E y → C E u ∈ B := by
        intro u hu hnx hny
        have hux : ¬ Reach ep E u x := by
          intro h
          apply hnx; ext v; simp only [C, Finset.mem_filter]
          exact ⟨fun ⟨hv, h1⟩ => ⟨hv, Relation.ReflTransGen.trans (reach_symm h) h1⟩,
                 fun ⟨hv, h1⟩ => ⟨hv, Relation.ReflTransGen.trans h h1⟩⟩
        have huy : ¬ Reach ep E u y := by
          intro h
          apply hny; ext v; simp only [C, Finset.mem_filter]
          exact ⟨fun ⟨hv, h1⟩ => ⟨hv, Relation.ReflTransGen.trans (reach_symm h) h1⟩,
                 fun ⟨hv, h1⟩ => ⟨hv, Relation.ReflTransGen.trans h h1⟩⟩
        rw [← hC_eq u hux huy]
        exact Finset.mem_image_of_mem _ hu
      have hsub_all : A ⊆ B ∪ {C E x, C E y} := by
        intro S hS
        rcases Finset.mem_image.1 hS with ⟨u, hu, rfl⟩
        by_cases h1 : C E u = C E x
        · rw [h1]; simp
        · by_cases h2 : C E u = C E y
          · rw [h2]; simp
          · exact Finset.mem_union_left _ (hsub1 u hu h1 h2)
      by_cases hxA : C E x ∈ A
      · by_cases hyA : C E y ∈ A
        · -- Both C E x and C E y are in A. Then C (insert e E) x ∈ B!
          rcases Finset.mem_image.1 hxA with ⟨ux, huxV, huxeq⟩
          have hux_reach : Reach ep E ux x := by
            have : ux ∈ C E ux := Finset.mem_filter.2 ⟨huxV, Relation.ReflTransGen.refl⟩
            rw [huxeq] at this
            exact reach_symm (Finset.mem_filter.1 this).2
          have hCx_mem_B : C (insert e E) x ∈ B := by
            rw [← hCx ux hux_reach]
            exact Finset.mem_image_of_mem _ huxV
          -- If C E x = C E y, then A ⊆ B ∪ {C E x}, wait: even better, if C E x ≠ C E y,
          -- then C (insert e E) x is strictly larger than C E x and C E y, so it's NOT in A \ {C E x, C E y}!
          by_cases hxyeq : C E x = C E y
          · have hsub' : A.erase (C E x) ⊆ B := by
              intro S hS
              rcases Finset.mem_erase.1 hS with ⟨hne, hSA⟩
              rcases Finset.mem_image.1 hSA with ⟨u, hu, rfl⟩
              exact hsub1 u hu hne (by rwa [← hxyeq])
            have := Finset.card_le_card hsub'
            rw [Finset.card_erase_of_mem hxA] at this
            omega
          · have hsub' : (A.erase (C E x)).erase (C E y) ⊆ B.erase (C (insert e E) x) := by
              intro S hS
              rcases Finset.mem_erase.1 hS with ⟨hne2, hS1⟩
              rcases Finset.mem_erase.1 hS1 with ⟨hne1, hSA⟩
              rcases Finset.mem_image.1 hSA with ⟨u, hu, rfl⟩
              refine Finset.mem_erase.2 ⟨?_, hsub1 u hu hne1 hne2⟩
              intro hEq
              have : ux ∈ C (insert e E) x := by
                rw [← hCx ux hux_reach]
                exact Finset.mem_filter.2 ⟨huxV, Relation.ReflTransGen.refl⟩
              rw [← hEq] at this
              have hru : Reach ep E u ux := (Finset.mem_filter.1 this).2
              have hrx : Reach ep E u x := Relation.ReflTransGen.trans hru hux_reach
              apply hne1
              ext v; simp only [C, Finset.mem_filter]
              exact ⟨fun ⟨hv, h1⟩ => ⟨hv, Relation.ReflTransGen.trans (reach_symm hrx) h1⟩,
                     fun ⟨hv, h1⟩ => ⟨hv, Relation.ReflTransGen.trans hrx h1⟩⟩
            have hle := Finset.card_le_card hsub'
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxyeq, hyA⟩),
                Finset.card_erase_of_mem hxA,
                Finset.card_erase_of_mem hCx_mem_B] at hle
            have hBpos : 1 ≤ B.card := Finset.card_pos.2 ⟨_, hCx_mem_B⟩
            omega
        · have hsub' : A.erase (C E x) ⊆ B := by
            intro S hS
            rcases Finset.mem_erase.1 hS with ⟨hne, hSA⟩
            rcases Finset.mem_image.1 hSA with ⟨u, hu, rfl⟩
            exact hsub1 u hu hne (fun h => hyA (h ▸ hSA))
          have := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hxA] at this
          omega
      · by_cases hyA : C E y ∈ A
        · have hsub' : A.erase (C E y) ⊆ B := by
            intro S hS
            rcases Finset.mem_erase.1 hS with ⟨hne, hSA⟩
            rcases Finset.mem_image.1 hSA with ⟨u, hu, rfl⟩
            exact hsub1 u hu (fun h => hxA (h ▸ hSA)) hne
          have := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hyA] at this
          omega
        · have hsub' : A ⊆ B := by
            intro S hS
            rcases Finset.mem_image.1 hS with ⟨u, hu, rfl⟩
            exact hsub1 u hu (fun h => hxA (h ▸ hS)) (fun h => hyA (h ▸ hS))
          have := Finset.card_le_card hsub'
          omega
    change (V.image (fun u => V.filter (fun v => Reach ep E u v))).card ≤
      (V.image (fun u => V.filter (fun v => Reach ep (insert e E) u v))).card + 1 at hcomps
    omega

lemma card_le_edges_add_one_of_connected {V : Finset α} (hV : V.Nonempty)
    (ep : β → Sym2 α) (E : Finset β)
    (hconn : ∀ u ∈ V, ∀ v ∈ V, Reach ep E u v) :
    V.card ≤ E.card + 1 := by
  classical
  have h1 := card_le_edges_add_comps V ep E
  have h2 : (V.image (fun u => V.filter (fun v => Reach ep E u v))).card = 1 := by
    rcases hV with ⟨u₀, hu₀⟩
    have heq : V.image (fun u => V.filter (fun v => Reach ep E u v)) = {V} := by
      ext S
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, rfl⟩
        ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hv; exact hconn u hu v hv
      · rintro rfl
        refine ⟨u₀, hu₀, ?_⟩
        ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hv; exact hconn u₀ hu₀ v hv
    rw [heq, Finset.card_singleton]
  omega

end GraphBound

-- Now instantiate the reflective Rauzy graph at level k!
noncomputable def rEndpts (k : ℕ) (e : Finset (List Bool)) : Sym2 (Finset (List Bool)) :=
  match e.toList with
  | [] => s(∅, ∅)
  | z :: _ => s(rclass (z.take k), rclass (z.drop 1))

lemma rEndpts_rclass {y : List Bool} {k : ℕ} (hlen : y.length = k + 1) :
    rEndpts k (rclass y) = s(rclass (y.take k), rclass (y.drop 1)) := by
  unfold rEndpts
  cases h : (rclass y).toList with
  | nil =>
    have hmem : y ∈ (rclass y).toList := Finset.mem_toList.2 (by simp [rclass])
    rw [h] at hmem; simp at hmem
  | cons z zs =>
    dsimp only
    have hmem : z ∈ rclass y := Finset.mem_toList.1 (by rw [h]; simp)
    simp only [rclass, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · obtain ⟨h1, h2⟩ := rclass_take_drop_reverse hlen
      rw [h1, h2, Sym2.eq_swap]

lemma r_step_bound {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((facs n f (k + 1)).filter fun l => l = l.reverse).card +
      ((facs n f k).image rclass).card ≤
      ((facs n f (k + 1)).image rclass).card + 1 := by
  classical
  set V := (facs n f k).image rclass
  set E := (facs n f (k + 1)).image rclass
  set L := (facs n f (k + 1)).filter fun l => l = l.reverse
  set E_loop := L.image rclass
  set E_nl := E \ E_loop
  have hL_inj : Set.InjOn rclass L := by
    intro x hx y hy heq
    rw [rclass_eq_iff] at heq
    rcases heq with rfl | h
    · rfl
    · have hyrev := (Finset.mem_filter.1 hy).2
      rwa [← hyrev] at h
  have hEloop_sub : E_loop ⊆ E := Finset.image_subset_image (Finset.filter_subset _ _)
  have hEloop_card : E_loop.card = L.card := Finset.card_image_of_injOn hL_inj
  have hcard_split : E_nl.card + E_loop.card = E.card := Finset.card_sdiff_add_card_eq_card hEloop_sub
  -- Show (V, E_nl) is connected!
  have hstep : ∀ i, Reach (rEndpts k) E_nl (rclass (cfac f i k)) (rclass (cfac f (i + 1) k)) := by
    intro i
    set y := cfac f i (k + 1)
    have hy_len : y.length = k + 1 := cfac_length _ _ _
    have hy_mem : y ∈ facs n f (k + 1) := cfac_mem_facs hn hf i (k + 1)
    have hy_take : y.take k = cfac f i k := cfac_take f i (k + 1) k (by omega)
    have hy_drop : y.drop 1 = cfac f (i + 1) k := cfac_drop f i (k + 1) 1 (by omega)
    by_cases hpal : y = y.reverse
    · have heq := (pal_iff_rclass_take_drop hy_len).1 hpal
      rw [hy_take, hy_drop] at heq
      rw [heq]; exact Relation.ReflTransGen.refl
    · have hnotloop : rclass y ∉ E_loop := by
        intro hmem
        rcases Finset.mem_image.1 hmem with ⟨z, hz, heq⟩
        rw [rclass_eq_iff] at heq
        have hzrev := (Finset.mem_filter.1 hz).2
        rcases heq with h | h
        · exact hpal (h ▸ hzrev)
        · have hyz : y = z := by rw [← List.reverse_reverse y, ← h, ← hzrev]
          exact hpal (by rw [hyz]; exact hzrev)
      have hed : rclass y ∈ E_nl := Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hy_mem, hnotloop⟩
      refine Relation.ReflTransGen.single ⟨rclass y, hed, ?_⟩
      rw [rEndpts_rclass hy_len, hy_take, hy_drop]
  have hwalk : ∀ a d, Reach (rEndpts k) E_nl (rclass (cfac f a k)) (rclass (cfac f (a + d) k)) := by
    intro a d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      have hs := hstep (a + d)
      rw [Nat.add_assoc] at hs
      exact Relation.ReflTransGen.trans ih hs
  have hconn : ∀ u ∈ V, ∀ v ∈ V, Reach (rEndpts k) E_nl u v := by
    intro u hu v hv
    rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
    rcases (mem_facs_iff hn hf).1 hx with ⟨i, rfl⟩
    rcases (mem_facs_iff hn hf).1 hy with ⟨j, rfl⟩
    have h1 := hwalk (i % n) (n + j % n - i % n)
    have hA : cfac f (i % n) k = cfac f i k := cfac_mod hn hf i k
    have hB : cfac f (i % n + (n + j % n - i % n)) k = cfac f j k := by
      have hi := Nat.mod_lt i hn
      have : i % n + (n + j % n - i % n) = j % n + n := by omega
      rw [this, cfac_periodic hf, cfac_mod hn hf j k]
    rwa [hA, hB] at h1
  have hVne : V.Nonempty := ⟨rclass (cfac f 0 k), Finset.mem_image_of_mem _ (cfac_mem_facs hn hf 0 k)⟩
  have hgb := card_le_edges_add_one_of_connected hVne (rEndpts k) E_nl hconn
  omega

lemma r_step_bound_not_revClosed {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hnot : ∃ y₀ ∈ facs n f (k + 1), y₀.reverse ∉ facs n f (k + 1)) :
    ((facs n f (k + 1)).filter fun l => l = l.reverse).card +
      ((facs n f k).image rclass).card ≤
      ((facs n f (k + 1)).image rclass).card := by
  classical
  rcases hnot with ⟨y₀, hy₀_mem, hy₀_nrev⟩
  have hy₀_len : y₀.length = k + 1 := length_of_mem_facs hy₀_mem
  have hy₀_npal : y₀ ≠ y₀.reverse := fun h => hy₀_nrev (h ▸ hy₀_mem)
  set V := (facs n f k).image rclass
  set E := (facs n f (k + 1)).image rclass
  set L := (facs n f (k + 1)).filter fun l => l = l.reverse
  set E_loop := L.image rclass
  set E_nl := E \ E_loop
  set e₀ := rclass y₀
  set E' := E_nl.erase e₀
  have hL_inj : Set.InjOn rclass L := by
    intro x hx y hy heq
    rw [rclass_eq_iff] at heq
    rcases heq with rfl | h
    · rfl
    · have hyrev := (Finset.mem_filter.1 hy).2
      rwa [← hyrev] at h
  have hEloop_sub : E_loop ⊆ E := Finset.image_subset_image (Finset.filter_subset _ _)
  have hEloop_card : E_loop.card = L.card := Finset.card_image_of_injOn hL_inj
  have hcard_split : E_nl.card + E_loop.card = E.card := Finset.card_sdiff_add_card_eq_card hEloop_sub
  have he₀_nl : e₀ ∈ E_nl := by
    refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hy₀_mem, ?_⟩
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨z, hz, heq⟩
    rw [rclass_eq_iff] at heq
    have hzrev := (Finset.mem_filter.1 hz).2
    rcases heq with h | h
    · exact hy₀_npal (h ▸ hzrev)
    · have hyz : y₀ = z := by rw [← List.reverse_reverse y₀, ← h, ← hzrev]
      exact hy₀_npal (by rw [hyz]; exact hzrev)
  have hE'_card : E'.card + 1 = E_nl.card := by
    rw [Finset.card_erase_of_mem he₀_nl]
    have : 1 ≤ E_nl.card := Finset.card_pos.2 ⟨e₀, he₀_nl⟩
    omega
  -- Prove u₀ = rclass (y₀.take k) and v₀ = rclass (y₀.drop 1) are connected in E'!
  set u₀ := rclass (y₀.take k)
  set v₀ := rclass (y₀.drop 1)
  have hu₀v₀ : Reach (rEndpts k) E' u₀ v₀ := by
    by_contra hnr
    let c : ℕ → Finset (List Bool) := fun i => rclass (cfac f i k)
    let ind : ℕ → ℤ := fun i => if Reach (rEndpts k) E' u₀ (c i) then 1 else 0
    have htele : ∑ i ∈ Finset.range n, (ind (i + 1) - ind i) = 0 := by
      have h1 : ∀ m, ∑ i ∈ Finset.range m, (ind (i + 1) - ind i) = ind m - ind 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [h1 n]
      have hcn : c n = c 0 := by
        simpa [c] using congrArg rclass (cfac_periodic hf 0 k)
      simp [ind, hcn]
    have hle0 : ∀ i ∈ Finset.range n, ind (i + 1) - ind i ≤ 0 := by
      intro i _
      set y := cfac f i (k + 1)
      have hy_len : y.length = k + 1 := cfac_length _ _ _
      have hy_mem : y ∈ facs n f (k + 1) := cfac_mem_facs hn hf i (k + 1)
      have hy_take : y.take k = cfac f i k := cfac_take f i (k + 1) k (by omega)
      have hy_drop : y.drop 1 = cfac f (i + 1) k := cfac_drop f i (k + 1) 1 (by omega)
      by_cases heq : rclass y = e₀
      · -- Since y₀.reverse ∉ facs, y MUST equal y₀!
        have hy_eq : y = y₀ := by
          rw [rclass_eq_iff] at heq
          rcases heq with h | h
          · exact h
          · exact absurd (h ▸ hy_mem) hy₀_nrev
        have hci : c i = u₀ := by simp [c, ← hy_take, hy_eq, u₀]
        have hci1 : c (i + 1) = v₀ := by simp [c, ← hy_drop, hy_eq, v₀]
        have h1 : ind i = 1 := by
          dsimp only [ind]
          rw [hci, if_pos (show Reach (rEndpts k) E' u₀ u₀ from Relation.ReflTransGen.refl)]
        have h2 : ind (i + 1) = 0 := by simp [ind, hci1, hnr]
        omega
      · -- Otherwise, either y is a palindrome (c i = c (i+1)), or rclass y ∈ E'!
        by_cases hpal : y = y.reverse
        · have hceq : c i = c (i + 1) := by
            have := (pal_iff_rclass_take_drop hy_len).1 hpal
            rwa [hy_take, hy_drop] at this
          simp [ind, hceq]
        · have hnotloop : rclass y ∉ E_loop := by
            intro hmem
            rcases Finset.mem_image.1 hmem with ⟨z, hz, heqz⟩
            rw [rclass_eq_iff] at heqz
            have hzrev := (Finset.mem_filter.1 hz).2
            rcases heqz with h | h
            · exact hpal (h ▸ hzrev)
            · have hyz : y = z := by rw [← List.reverse_reverse y, ← h, ← hzrev]
              exact hpal (by rw [hyz]; exact hzrev)
          have hed : rclass y ∈ E' :=
            Finset.mem_erase.2 ⟨heq, Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hy_mem, hnotloop⟩⟩
          have hadj : Adj (rEndpts k) E' (c i) (c (i + 1)) := by
            refine ⟨rclass y, hed, ?_⟩
            rw [rEndpts_rclass hy_len, hy_take, hy_drop]
          have hiff : Reach (rEndpts k) E' u₀ (c (i + 1)) ↔ Reach (rEndpts k) E' u₀ (c i) :=
            ⟨fun h => Relation.ReflTransGen.tail h (adj_symm hadj),
             fun h => Relation.ReflTransGen.tail h hadj⟩
          simp [ind, hiff]
    -- And there is an i₀ < n where cfac f i₀ (k + 1) = y₀, giving ind (i₀ + 1) - ind i₀ = -1 < 0!
    rcases (Finset.mem_image.1 hy₀_mem) with ⟨i₀, hi₀_mem, hi₀_eq⟩
    have hlt0 : ind (i₀ + 1) - ind i₀ < 0 := by
      have hy_take : y₀.take k = cfac f i₀ k := by rw [← hi₀_eq]; exact cfac_take f i₀ (k + 1) k (by omega)
      have hy_drop : y₀.drop 1 = cfac f (i₀ + 1) k := by rw [← hi₀_eq]; exact cfac_drop f i₀ (k + 1) 1 (by omega)
      have hci : c i₀ = u₀ := by simp [c, ← hy_take, u₀]
      have hci1 : c (i₀ + 1) = v₀ := by simp [c, ← hy_drop, v₀]
      have h1 : ind i₀ = 1 := by
        dsimp only [ind]
        rw [hci, if_pos (show Reach (rEndpts k) E' u₀ u₀ from Relation.ReflTransGen.refl)]
      have h2 : ind (i₀ + 1) = 0 := by simp [ind, hci1, hnr]
      omega
    have hsum_neg : ∑ i ∈ Finset.range n, (ind (i + 1) - ind i) < 0 := by
      have := Finset.sum_lt_sum hle0 ⟨i₀, hi₀_mem, hlt0⟩
      simpa using this
    omega
  -- Now every step in the circular walk is reachable in E' (using hu₀v₀ when the edge is e₀)!
  have hstep : ∀ i, Reach (rEndpts k) E' (rclass (cfac f i k)) (rclass (cfac f (i + 1) k)) := by
    intro i
    set y := cfac f i (k + 1)
    have hy_len : y.length = k + 1 := cfac_length _ _ _
    have hy_mem : y ∈ facs n f (k + 1) := cfac_mem_facs hn hf i (k + 1)
    have hy_take : y.take k = cfac f i k := cfac_take f i (k + 1) k (by omega)
    have hy_drop : y.drop 1 = cfac f (i + 1) k := cfac_drop f i (k + 1) 1 (by omega)
    by_cases heq : rclass y = e₀
    · have hy_eq : y = y₀ := by
        rw [rclass_eq_iff] at heq
        rcases heq with h | h
        · exact h
        · exact absurd (h ▸ hy_mem) hy₀_nrev
      rw [← hy_take, ← hy_drop, hy_eq]
      exact hu₀v₀
    · by_cases hpal : y = y.reverse
      · have hceq := (pal_iff_rclass_take_drop hy_len).1 hpal
        rw [hy_take, hy_drop] at hceq
        rw [hceq]; exact Relation.ReflTransGen.refl
      · have hnotloop : rclass y ∉ E_loop := by
          intro hmem
          rcases Finset.mem_image.1 hmem with ⟨z, hz, heqz⟩
          rw [rclass_eq_iff] at heqz
          have hzrev := (Finset.mem_filter.1 hz).2
          rcases heqz with h | h
          · exact hpal (h ▸ hzrev)
          · have hyz : y = z := by rw [← List.reverse_reverse y, ← h, ← hzrev]
            exact hpal (by rw [hyz]; exact hzrev)
        have hed : rclass y ∈ E' :=
          Finset.mem_erase.2 ⟨heq, Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hy_mem, hnotloop⟩⟩
        refine Relation.ReflTransGen.single ⟨rclass y, hed, ?_⟩
        rw [rEndpts_rclass hy_len, hy_take, hy_drop]
  have hwalk : ∀ a d, Reach (rEndpts k) E' (rclass (cfac f a k)) (rclass (cfac f (a + d) k)) := by
    intro a d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      have hs := hstep (a + d)
      rw [Nat.add_assoc] at hs
      exact Relation.ReflTransGen.trans ih hs
  have hconn : ∀ u ∈ V, ∀ v ∈ V, Reach (rEndpts k) E' u v := by
    intro u hu v hv
    rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
    rcases (mem_facs_iff hn hf).1 hx with ⟨i, rfl⟩
    rcases (mem_facs_iff hn hf).1 hy with ⟨j, rfl⟩
    have h1 := hwalk (i % n) (n + j % n - i % n)
    have hA : cfac f (i % n) k = cfac f i k := cfac_mod hn hf i k
    have hB : cfac f (i % n + (n + j % n - i % n)) k = cfac f j k := by
      have hi := Nat.mod_lt i hn
      have : i % n + (n + j % n - i % n) = j % n + n := by omega
      rw [this, cfac_periodic hf, cfac_mod hn hf j k]
    rwa [hA, hB] at h1
  have hVne : V.Nonempty := ⟨rclass (cfac f 0 k), Finset.mem_image_of_mem _ (cfac_mem_facs hn hf 0 k)⟩
  have hgb := card_le_edges_add_one_of_connected hVne (rEndpts k) E' hconn
  omega

lemma not_revClosed_mono {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hnot : ∃ y ∈ facs n f (k + 1), y.reverse ∉ facs n f (k + 1)) :
    ∃ y' ∈ facs n f (k + 2), y'.reverse ∉ facs n f (k + 2) := by
  rcases hnot with ⟨y, hy_mem, hy_nrev⟩
  rcases (mem_facs_iff hn hf).1 hy_mem with ⟨i, rfl⟩
  refine ⟨cfac f i (k + 2), cfac_mem_facs hn hf i (k + 2), ?_⟩
  intro hrev
  apply hy_nrev
  rcases (mem_facs_iff hn hf).1 hrev with ⟨j, hj⟩
  -- (cfac f i (k + 1)).reverse is the length-(k + 1) suffix of (cfac f i (k + 2)).reverse = cfac f j (k + 2)!
  have hsuf : (cfac f i (k + 1)).reverse = cfac f (j + 1) (k + 1) := by
    have hdrop : (cfac f i (k + 2)).reverse.drop 1 = (cfac f i (k + 1)).reverse := by
      apply List.ext_getElem
      · simp [cfac]
      · intro t ht1 ht2
        simp only [List.length_drop, List.length_reverse, cfac_length] at ht1
        rw [List.getElem_drop, List.getElem_reverse, List.getElem_reverse, cfac_getElem, cfac_getElem]
        simp only [cfac_length]
        congr 1; omega
    rw [← hdrop, ← hj, cfac_drop f j (k + 2) 1 (by omega)]
    rfl
  rw [hsuf]
  exact cfac_mem_facs hn hf (j + 1) (k + 1)

lemma cpals_le_of_not_revClosed_at {n : ℕ} (hn : 2 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k₀ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n - 1)
    (hnot : ∃ y ∈ facs n f (k₀ + 1), y.reverse ∉ facs n f (k₀ + 1)) :
    (cpals n f).card ≤ n + (k₀ - 1) := by
  have hn0 : 0 < n := by omega
  have hnot_ge : ∀ k, k₀ ≤ k → ∃ y ∈ facs n f (k + 1), y.reverse ∉ facs n f (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k₀ = k + 1
      · rwa [← h]
      · exact not_revClosed_mono hn0 hf (ih (by omega))
  -- Define R m = ((facs n f m).image rclass).card and P m = ((facs n f m).filter pal).card
  let R : ℕ → ℕ := fun m => ((facs n f m).image rclass).card
  let P : ℕ → ℕ := fun m => ((facs n f m).filter fun l => l = l.reverse).card
  have hP1 : P 1 ≤ R 1 := by
    have hinj : Set.InjOn rclass ((facs n f 1).filter fun l => l = l.reverse) := by
      intro x hx y hy heq
      rw [rclass_eq_iff] at heq
      rcases heq with rfl | h
      · rfl
      · rwa [← (Finset.mem_filter.1 hy).2] at h
    calc P 1 = (((facs n f 1).filter fun l => l = l.reverse).image rclass).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ R 1 := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  -- Induction on m from 1 to n: ∑_{j=1}^m P j + ... <= R m + min (m - 1) (k₀ - 1)
  have hsum : ∀ m, 1 ≤ m → m ≤ n →
      (∑ j ∈ Finset.Icc 1 m, P j) ≤ R m + min (m - 1) (k₀ - 1) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simpa using hP1
      · have hstep_sum : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep_sum, Finset.sum_insert (by simp)]
        have ih' := ih (by omega) (by omega)
        by_cases hmk : k₀ ≤ m
        · have hbd := r_step_bound_not_revClosed hn0 hf (k := m) (by omega) (by omega) (hnot_ge m hmk)
          have hmin : min m (k₀ - 1) = min (m - 1) (k₀ - 1) := by omega
          have : P (m + 1) + R m ≤ R (m + 1) := hbd
          omega
        · have hbd := r_step_bound hn0 hf (k := m) (by omega) (by omega)
          have : P (m + 1) + R m ≤ R (m + 1) + 1 := hbd
          omega
  have hfinal := hsum n (by omega) le_rfl
  rw [← cpals_card_eq_sum] at hfinal
  have hRn : R n ≤ n := by
    calc R n ≤ (facs n f n).card := Finset.card_image_le
      _ ≤ n := facs_card_le n f n
  omega

lemma div_mod_eq {t c : ℕ} : (t / c) * c + t % c = t := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod t c

lemma div_lt_of_lt_mul' {t a c : ℕ} (h : t < a * c) : t / c < a :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

lemma bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

-- Section G: Special factors, interlaced occurrences, Type I and Type II

def specials (n : ℕ) (f : ℕ → Bool) (k : ℕ) : Finset (List Bool) :=
  (facs n f k).filter fun u => u ++ [false] ∈ facs n f (k + 1) ∧ u ++ [true] ∈ facs n f (k + 1)

lemma mem_specials_iff {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} {u : List Bool} :
    u ∈ specials n f k ↔
      ∃ i j, cfac f i k = u ∧ cfac f j k = u ∧ f (i + k) ≠ f (j + k) := by
  simp only [specials, Finset.mem_filter, mem_facs_iff hn hf]
  constructor
  · rintro ⟨_, ⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [cfac_snoc] at hi hj
    have hi_len := congrArg List.length hi
    have hj_len := congrArg List.length hj
    simp only [List.length_append, cfac_length, List.length_singleton] at hi_len hj_len
    have hu_len : u.length = k := by omega
    have hi1 : cfac f i k = u := by
      have := congrArg (List.take k) hi
      simpa [List.take_append_of_le_length, cfac_length, hu_len] using this
    have hj1 : cfac f j k = u := by
      have := congrArg (List.take k) hj
      simpa [List.take_append_of_le_length, cfac_length, hu_len] using this
    have hi2 : f (i + k) = false := by
      have := congrArg (List.drop k) hi
      simpa [List.drop_append_of_le_length, cfac_length, hu_len] using this
    have hj2 : f (j + k) = true := by
      have := congrArg (List.drop k) hj
      simpa [List.drop_append_of_le_length, cfac_length, hu_len] using this
    exact ⟨i, j, hi1, hj1, by rw [hi2, hj2]; decide⟩
  · rintro ⟨i, j, hi, hj, hne⟩
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · cases hfi : f (i + k)
      · exact ⟨i, by rw [cfac_snoc, hi, hfi]⟩
      · have hfj : f (j + k) = false := by cases h : f (j + k) <;> simp_all
        exact ⟨j, by rw [cfac_snoc, hj, hfj]⟩
    · cases hfi : f (i + k)
      · have hfj : f (j + k) = true := by cases h : f (j + k) <;> simp_all
        exact ⟨j, by rw [cfac_snoc, hj, hfj]⟩
      · exact ⟨i, by rw [cfac_snoc, hi, hfi]⟩

lemma unique_right_ext {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} {u : List Bool} (hns : u ∉ specials n f k)
    {i j : ℕ} (hi : cfac f i k = u) (hj : cfac f j k = u) :
    f (i + k) = f (j + k) := by
  by_contra hne
  exact hns ((mem_specials_iff hn hf).2 ⟨i, j, hi, hj, hne⟩)

-- Periodic word defined by repeating f[a .. a + p - 1]
def repF (f : ℕ → Bool) (a p : ℕ) (t : ℕ) : Bool := f (a + t % p)

lemma repF_periodic (f : ℕ → Bool) (a p t : ℕ) : repF f a p (t + p) = repF f a p t := by
  simp [repF]

lemma repF_eq_of_hasPeriod {f : ℕ → Bool} {a m p : ℕ} (hp : 0 < p)
    (hper : HasPeriodOn f a m p) {t : ℕ} (ht : t < m) :
    repF f a p t = f (a + t) := by
  simp only [repF]
  have h1 := hasPeriodOn_mul hper (t / p) (t % p) (by
    have hdiv := Nat.div_add_mod t p
    have hmul := Nat.mul_comm (t / p) p
    omega)
  have h2 : a + t % p + t / p * p = a + t := by
    have hdiv := Nat.div_add_mod t p
    have hmul := Nat.mul_comm (t / p) p
    omega
  rw [h2] at h1
  exact h1.symm

lemma hasPeriodOn_of_cfac_eq {f : ℕ → Bool} {i j k : ℕ} (hij : i < j)
    (heq : cfac f i k = cfac f j k) :
    HasPeriodOn f i (j - i + k) (j - i) := by
  rw [cfac_eq_iff] at heq
  intro t ht
  have ht' : t < k := by omega
  have := heq t ht'
  have h1 : i + t + (j - i) = j + t := by omega
  rw [h1, this]

-- Helper for interlaced occurrences: bound the 4th gap I₄ <= n - k - 2
lemma interlaced_gap_le {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k i₁ i₂ i₃ i₄ : ℕ}
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) (h41 : i₄ < i₁ + n)
    (hU : cfac f i₁ k = cfac f i₃ k) (hV : cfac f i₂ k = cfac f i₄ k)
    (hneU : f (i₁ + k) ≠ f (i₃ + k)) :
    i₁ + n - i₄ ≤ n - k - 2 := by
  set P₁ := i₃ - i₁
  set P₂ := i₄ - i₂
  have hP₁ : 0 < P₁ := by omega
  have hP₂ : 0 < P₂ := by omega
  have hper1 : HasPeriodOn f i₁ (P₁ + k) P₁ := hasPeriodOn_of_cfac_eq (by omega) hU
  have hper2 : HasPeriodOn f i₂ (P₂ + k) P₂ := hasPeriodOn_of_cfac_eq (by omega) hV
  -- Compare g₁(t) = repF f i₁ P₁ (t + (i₂ - i₁)) and g₂(t) = repF f i₂ P₂ t
  let g₁ : ℕ → Bool := fun t => repF f i₁ P₁ (t + (i₂ - i₁))
  let g₂ : ℕ → Bool := fun t => repF f i₂ P₂ t
  have hg₁_per : ∀ t, g₁ (t + P₁) = g₁ t := by
    intro t; simp only [g₁]
    have : t + P₁ + (i₂ - i₁) = (t + (i₂ - i₁)) + P₁ := by omega
    rw [this, repF_periodic]
  have hg₂_per : ∀ t, g₂ (t + P₂) = g₂ t := fun t => repF_periodic f i₂ P₂ t
  have hagree : ∀ t < (i₃ - i₂) + k, g₁ t = g₂ t := by
    intro t ht
    have h1 : g₁ t = f (i₁ + (t + (i₂ - i₁))) := repF_eq_of_hasPeriod hP₁ hper1 (by omega)
    have h2 : g₂ t = f (i₂ + t) := repF_eq_of_hasPeriod hP₂ hper2 (by omega)
    rw [h1, h2]; congr 1; omega
  have hdiff : g₁ ((i₃ - i₂) + k) ≠ g₂ ((i₃ - i₂) + k) := by
    have h1 : g₁ ((i₃ - i₂) + k) = f (i₁ + k) := by
      simp only [g₁]
      have hA : (i₃ - i₂) + k + (i₂ - i₁) = k + P₁ := by omega
      rw [hA, repF_periodic]
      exact repF_eq_of_hasPeriod hP₁ hper1 (by omega)
    have h2 : g₂ ((i₃ - i₂) + k) = f (i₃ + k) := by
      have hA := repF_eq_of_hasPeriod hP₂ hper2 (t := (i₃ - i₂) + k) (by omega)
      have hB : i₂ + ((i₃ - i₂) + k) = i₃ + k := by omega
      rwa [hB] at hA
    rw [h1, h2]; exact hneU
  have hlt : (i₃ - i₂) + k < P₁ + P₂ - Nat.gcd P₁ P₂ := by
    by_contra hge
    push Not at hge
    have hall := periodic_agree_eq hP₁ hP₂ hg₁_per hg₂_per (fun t ht => hagree t (by omega))
    exact hdiff (hall ((i₃ - i₂) + k))
  have hgcd : 1 ≤ Nat.gcd P₁ P₂ := Nat.gcd_pos_of_pos_left P₂ hP₁
  omega

lemma interlaced_occurrences {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k i₁ i₂ i₃ i₄ : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) (h41 : i₄ < i₁ + n)
    (hU : cfac f i₁ k = cfac f i₃ k) (hV : cfac f i₂ k = cfac f i₄ k) :
    f (i₁ + k) = f (i₃ + k) ∨ f (i₂ + k) = f (i₄ + k) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hneU, hneV⟩
  have hn0 : 0 < n := by omega
  have hI4 : i₁ + n - i₄ ≤ n - k - 2 :=
    interlaced_gap_le hn0 hf h12 h23 h34 h41 hU hV hneU
  have hI1 : i₂ - i₁ ≤ n - k - 2 := by
    have h := interlaced_gap_le hn0 hf h23 h34 h41 (by omega : i₁ + n < i₂ + n)
      hV (by rw [cfac_periodic hf]; exact hU.symm) hneV
    omega
  have hI2 : i₄ - i₃ ≤ n - k - 2 := by
    have h := interlaced_gap_le hn0 hf h41 (by omega : i₁ + n < i₂ + n)
      (by omega : i₂ + n < i₃ + n) (by omega : i₃ + n < i₄ + n)
      (by rw [cfac_periodic hf]; exact hV.symm)
      (by rw [cfac_periodic hf, cfac_periodic hf]; exact hU)
      (by have : i₂ + n + k = (i₂ + k) + n := by omega
          rw [this, hf]; exact hneV.symm)
    omega
  have hI3 : i₃ - i₂ ≤ n - k - 2 := by
    have h := interlaced_gap_le hn0 hf h34 h41 (by omega : i₁ + n < i₂ + n)
      (by omega : i₂ + n < i₃ + n)
      (by rw [cfac_periodic hf]; exact hU.symm)
      (by rw [cfac_periodic hf]; exact hV.symm)
      (by have : i₁ + n + k = (i₁ + k) + n := by omega
          rw [this, hf]; exact hneU.symm)
    omega
  set I₁ := i₂ - i₁
  set I₂ := i₄ - i₃
  set I₃ := i₃ - i₂
  set I₄ := i₁ + n - i₄
  have h2bound : 2 * (n - k - 2) ≤ k + 1 := by omega
  have hIlt : I₁ < k ∧ I₂ < k ∧ I₃ < k ∧ I₄ < k := by omega
  -- Express f (i₁ + k) and f (i₃ + k) inside V = cfac f i₂ k!
  have hf1 : f (i₁ + k) = f (i₂ + (k - I₁)) := by congr 1; omega
  have hf3 : f (i₃ + k) = f (i₂ + (k - I₂)) := by
    have hV' := (cfac_eq_iff.1 hV) (k - I₂) (by omega)
    have hA : i₄ + (k - I₂) = i₃ + k := by omega
    rw [← hA, ← hV']
  have hI12_ne : I₁ ≠ I₂ := by
    intro heq
    rw [heq] at hf1
    exact hneU (hf1.trans hf3.symm)
  -- Express f (i₂ + k) and f (i₄ + k) inside U = cfac f i₃ k!
  have hf2 : f (i₂ + k) = f (i₃ + (k - I₃)) := by congr 1; omega
  have hf4 : f (i₄ + k) = f (i₃ + (k - I₄)) := by
    have hU' := (cfac_eq_iff.1 hU) (k - I₄) (by omega)
    have hA : i₁ + (k - I₄) + n = i₄ + k := by omega
    rw [← hA, hf, hU']
  have hI34_ne : I₃ ≠ I₄ := by
    intro heq
    rw [heq] at hf2
    exact hneV (hf2.trans hf4.symm)
  -- Prefix of V of length k - min I₁ I₂ has period |I₁ - I₂|!
  set a₁ := min I₁ I₂
  set b₁ := max I₁ I₂
  set d₁ := b₁ - a₁
  have hd₁ : 0 < d₁ := by omega
  have hUV_eq : ∀ t < k - I₁, f (i₂ + t) = f (i₁ + (I₁ + t)) := by
    intro t _; congr 1; omega
  have hUV_eq2 : ∀ t < k - I₂, f (i₂ + t) = f (i₁ + (I₂ + t)) := by
    intro t ht
    have hV' := (cfac_eq_iff.1 hV) t (by omega)
    have hU' := (cfac_eq_iff.1 hU) (I₂ + t) (by omega)
    have hA : i₄ + t = i₃ + (I₂ + t) := by omega
    rw [hV', hA, ← hU']
  have hpref : HasPeriodOn f i₂ (k - a₁) d₁ := by
    intro t ht
    have h1 : f (i₂ + t) = f (i₁ + (b₁ + t)) := by
      rcases le_total I₁ I₂ with hle | hle
      · have : b₁ = I₂ := max_eq_right hle
        rw [this]; exact hUV_eq2 t (by omega)
      · have : b₁ = I₁ := max_eq_left hle
        rw [this]; exact hUV_eq t (by omega)
    have h2 : f (i₂ + t + d₁) = f (i₁ + (b₁ + t)) := by
      have hA : i₂ + t + d₁ = i₂ + (t + d₁) := by omega
      rw [hA]
      rcases le_total I₁ I₂ with hle | hle
      · have : a₁ = I₁ := min_eq_left hle
        have : I₁ + (t + d₁) = b₁ + t := by omega
        rw [hUV_eq (t + d₁) (by omega), this]
      · have : a₁ = I₂ := min_eq_right hle
        have : I₂ + (t + d₁) = b₁ + t := by omega
        rw [hUV_eq2 (t + d₁) (by omega), this]
    rw [h2, h1]
  -- Suffix of V starting at a₂ = min I₃ I₄ of length k - a₂ has period d₂ = |I₃ - I₄|!
  set a₂ := min I₃ I₄
  set b₂ := max I₃ I₄
  set d₂ := b₂ - a₂
  have hd₂ : 0 < d₂ := by omega
  have hVU_eq : ∀ s, I₃ ≤ s → s < k → f (i₂ + s) = f (i₃ + (s - I₃)) := by
    intro s hs _; congr 1; omega
  have hVU_eq2 : ∀ s, I₄ ≤ s → s < k → f (i₂ + s) = f (i₃ + (s - I₄)) := by
    intro s hs1 hs2
    have hV' := (cfac_eq_iff.1 hV) s hs2
    have hU' := (cfac_eq_iff.1 hU) (s - I₄) (by omega)
    have hA : i₄ + s = (i₁ + (s - I₄)) + n := by omega
    rw [hV', hA, hf, hU']
  have hsuf : HasPeriodOn f (i₂ + a₂) (k - a₂) d₂ := by
    intro t ht
    have h1 : f (i₂ + a₂ + t) = f (i₃ + t) := by
      have hA : i₂ + a₂ + t = i₂ + (a₂ + t) := by omega
      rw [hA]
      rcases le_total I₃ I₄ with hle | hle
      · have ha : a₂ = I₃ := min_eq_left hle
        rw [hVU_eq (a₂ + t) (by omega) (by omega)]
        congr 1; omega
      · have ha : a₂ = I₄ := min_eq_right hle
        rw [hVU_eq2 (a₂ + t) (by omega) (by omega)]
        congr 1; omega
    have h2 : f (i₂ + a₂ + t + d₂) = f (i₃ + t) := by
      have hA : i₂ + a₂ + t + d₂ = i₂ + (b₂ + t) := by omega
      rw [hA]
      rcases le_total I₃ I₄ with hle | hle
      · have hb : b₂ = I₄ := max_eq_right hle
        rw [hVU_eq2 (b₂ + t) (by omega) (by omega)]
        congr 1; omega
      · have hb : b₂ = I₃ := max_eq_left hle
        rw [hVU_eq (b₂ + t) (by omega) (by omega)]
        congr 1; omega
    rw [h2, h1]
  -- Apply Fine-Wilf to overlap [i₂ + a₂, i₂ + (k - a₁)) of length k - a₁ - a₂!
  set g := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
  have hbm_le : b₁ + b₂ ≤ k + 1 := by omega
  have hov_len : d₁ + d₂ - g ≤ k - a₁ - a₂ := by omega
  have hov_p1 : HasPeriodOn f (i₂ + a₂) (k - a₁ - a₂) d₁ :=
    hasPeriodOn_sub hpref (by omega) (by omega)
  have hov_p2 : HasPeriodOn f (i₂ + a₂) (k - a₁ - a₂) d₂ :=
    hasPeriodOn_sub hsuf (by omega) (by omega)
  have hov_g : HasPeriodOn f (i₂ + a₂) (k - a₁ - a₂) g :=
    fine_wilf hd₁ hd₂ hov_p1 hov_p2 hov_len
  -- Extend g-periodicity to both [i₂, i₂ + (k - a₁)) and [i₂ + a₂, i₂ + k)!
  have hg_le1 : g ≤ d₁ := Nat.le_of_dvd hd₁ (Nat.gcd_dvd_left d₁ d₂)
  have hg_le2 : g ≤ d₂ := Nat.le_of_dvd hd₂ (Nat.gcd_dvd_right d₁ d₂)
  have hpref_g : HasPeriodOn f i₂ (k - a₁) g :=
    extend_period_div hd₁ hg_pos (Nat.gcd_dvd_left d₁ d₂) hpref (by omega) (by omega)
      (hasPeriodOn_sub hov_g (le_refl _) (by omega))
  have hsuf_g : HasPeriodOn f (i₂ + a₂) (k - a₂) g :=
    extend_period_div hd₂ hg_pos (Nat.gcd_dvd_right d₁ d₂) hsuf (le_refl _) (by omega)
      (hasPeriodOn_sub hov_g (le_refl _) (by omega))
  have hall_g : HasPeriodOn f i₂ k g := by
    have h := union_period hpref_g hsuf_g (by omega) (by omega) (by omega)
    have hlen : i₂ + a₂ + (k - a₂) - i₂ = k := by omega
    rwa [hlen] at h
  -- Now k - I₁ and k - I₂ are both < k and differ by d₁ (a multiple of g)!
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left d₁ d₂
  have hstep := hasPeriodOn_mul hall_g m (k - b₁) (by rw [Nat.mul_comm, ← hm]; omega)
  have hA : i₂ + (k - b₁) + m * g = i₂ + (k - a₁) := by rw [Nat.mul_comm, ← hm]; omega
  rw [hA] at hstep
  apply hneU
  rw [hf1, hf3]
  rcases le_total I₁ I₂ with hle | hle
  · have ha : a₁ = I₁ := min_eq_left hle
    have hb : b₁ = I₂ := max_eq_right hle
    rw [← ha, ← hb]; exact hstep
  · have ha : a₁ = I₂ := min_eq_right hle
    have hb : b₁ = I₁ := max_eq_left hle
    rw [← ha, ← hb]; exact hstep.symm

def IsTypeI (n : ℕ) (f : ℕ → Bool) (k : ℕ) (u : List Bool) : Prop :=
  ∃ i j, i < j ∧ j < i + k ∧ n ≤ j + k - i ∧
    cfac f i k = u ∧ cfac f j k = u ∧ f (i + k) ≠ f (j + k)

lemma typeII_of_not_typeI {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    {u : List Bool} (hsp : u ∈ specials n f k) (hnt : ¬ IsTypeI n f k u) :
    ∃ i j, i < j ∧ j - i ≤ n - k - 1 ∧
      cfac f i k = u ∧ cfac f j k = u ∧ f (i + k) ≠ f (j + k) := by
  have hn0 : 0 < n := by omega
  rcases (mem_specials_iff hn0 hf).1 hsp with ⟨i₀, j₀, hi₀, hj₀, hne₀⟩
  set i₁ := i₀ % n
  set j₁ := j₀ % n
  have hi₁ : cfac f i₁ k = u := by rw [cfac_mod hn0 hf, hi₀]
  have hj₁ : cfac f j₁ k = u := by rw [cfac_mod hn0 hf, hj₀]
  have hne₁ : f (i₁ + k) ≠ f (j₁ + k) := by
    have hA : f (i₁ + k) = f (i₀ + k) := periodic_of_mod_eq hn0 hf (by simp [i₁, Nat.add_mod])
    have hB : f (j₁ + k) = f (j₀ + k) := periodic_of_mod_eq hn0 hf (by simp [j₁, Nat.add_mod])
    rwa [hA, hB]
  have hne_ij : i₁ ≠ j₁ := by intro h; rw [h] at hne₁; exact hne₁ rfl
  -- Order them so a < b < a + n
  have hab : ∃ a b, a < b ∧ b < a + n ∧ cfac f a k = u ∧ cfac f b k = u ∧ f (a + k) ≠ f (b + k) := by
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact ⟨i₁, j₁, hlt, by have := Nat.mod_lt j₀ hn0; omega, hi₁, hj₁, hne₁⟩
    · exact ⟨j₁, i₁, hgt, by have := Nat.mod_lt i₀ hn0; omega, hj₁, hi₁, hne₁.symm⟩
  rcases hab with ⟨a, b, hab1, hab2, ha, hb, hne⟩
  by_cases hlt : b < a + k
  · have hlt2 : b + k - a < n := by
      by_contra hge
      push Not at hge
      exact hnt ⟨a, b, hab1, hlt, hge, ha, hb, hne⟩
    exact ⟨a, b, hab1, by omega, ha, hb, hne⟩
  · -- b >= a + k => (a + n) - b <= n - k < k (since 2*k > n for n >= 11, k >= 2n/3 - 1)
    have hlt' : a + n < b + k := by omega
    have hlt2 : (a + n) + k - b < n := by
      by_contra hge
      push Not at hge
      exact hnt ⟨b, a + n, hab2, hlt', hge, hb, by rwa [cfac_periodic hf],
        by have : a + n + k = (a + k) + n := by omega
           rw [this, hf]; exact hne.symm⟩
    exact ⟨b, a + n, hab2, by omega, hb, by rwa [cfac_periodic hf],
      by have : a + n + k = (a + k) + n := by omega
         rw [this, hf]; exact hne.symm⟩

lemma typeI_unique {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    {u v : List Bool} (hu : IsTypeI n f k u) (hv : v ∈ specials n f k) :
    v = u := by
  by_contra hne
  have hn0 : 0 < n := by omega
  rcases hu with ⟨i, j, hij, hjk, hge, hi, hj, hneU⟩
  have hper1 : HasPeriodOn f i (j - i + k) (j - i) := hasPeriodOn_of_cfac_eq hij (hi.trans hj.symm)
  have hper2 : HasPeriodOn f j (i + n - j + k) (i + n - j) :=
    hasPeriodOn_of_cfac_eq (by omega) (by rw [cfac_periodic hf]; exact hj.trans hi.symm)
  have h1le : j - i ≤ k := by omega
  have h2le : i + n - j ≤ k := by omega
  rcases (mem_specials_iff hn0 hf).1 hv with ⟨a₀, b₀, ha₀, hb₀, hneV₀⟩
  -- Shift a₀, b₀ into [i, i + n)
  let shift := fun x => i + (x + n - i % n) % n
  have hshift_mod : ∀ x, shift x % n = x % n := by
    intro x
    simp only [shift]
    have hi_lt : i % n < n := Nat.mod_lt i hn0
    have h1 : (i % n + (x + n - i % n)) % n = x % n := by
      have : i % n + (x + n - i % n) = x + n := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
    simpa [Nat.add_mod] using h1
  set a := shift a₀
  set b := shift b₀
  have ha_range : i ≤ a ∧ a < i + n :=
    ⟨Nat.le_add_right _ _, by dsimp only [a, shift]; have := Nat.mod_lt (a₀ + n - i % n) hn0; omega⟩
  have hb_range : i ≤ b ∧ b < i + n :=
    ⟨Nat.le_add_right _ _, by dsimp only [b, shift]; have := Nat.mod_lt (b₀ + n - i % n) hn0; omega⟩
  have ha : cfac f a k = v := by rw [← cfac_mod hn0 hf, hshift_mod, cfac_mod hn0 hf, ha₀]
  have hb : cfac f b k = v := by rw [← cfac_mod hn0 hf, hshift_mod, cfac_mod hn0 hf, hb₀]
  have hneV : f (a + k) ≠ f (b + k) := by
    have hA : f (a + k) = f (a₀ + k) := periodic_of_mod_eq hn0 hf (by rw [Nat.add_mod, hshift_mod, ← Nat.add_mod])
    have hB : f (b + k) = f (b₀ + k) := periodic_of_mod_eq hn0 hf (by rw [Nat.add_mod, hshift_mod, ← Nat.add_mod])
    rwa [hA, hB]
  have ha_nei : a ≠ i := by intro h; rw [h] at ha; exact hne (ha.symm.trans hi)
  have ha_nej : a ≠ j := by intro h; rw [h] at ha; exact hne (ha.symm.trans hj)
  have hb_nei : b ≠ i := by intro h; rw [h] at hb; exact hne (hb.symm.trans hi)
  have hb_nej : b ≠ j := by intro h; rw [h] at hb; exact hne (hb.symm.trans hj)
  -- On [i, j), f (t + k) = f (t + k - (j - i)) = v[k - (j - i)]
  have hdet1 : ∀ t, i ≤ t → t < j → cfac f t k = v → f (t + k) = f (t + (k - (j - i))) := by
    intro t ht1 ht2 _
    have := hper1 (t - i + (k - (j - i))) (by omega)
    have hA : i + (t - i + (k - (j - i))) + (j - i) = t + k := by omega
    have hB : i + (t - i + (k - (j - i))) = t + (k - (j - i)) := by omega
    rwa [hA, hB] at this
  have hdet2 : ∀ t, j ≤ t → t < i + n → cfac f t k = v → f (t + k) = f (t + (k - (i + n - j))) := by
    intro t ht1 ht2 _
    have := hper2 (t - j + (k - (i + n - j))) (by omega)
    have hA : j + (t - j + (k - (i + n - j))) + (i + n - j) = t + k := by omega
    have hB : j + (t - j + (k - (i + n - j))) = t + (k - (i + n - j)) := by omega
    rwa [hA, hB] at this
  have hsame1 : ∀ t₁ t₂, i ≤ t₁ → t₁ < j → i ≤ t₂ → t₂ < j →
      cfac f t₁ k = v → cfac f t₂ k = v → f (t₁ + k) = f (t₂ + k) := by
    intro t₁ t₂ h1l h1u h2l h2u ht1 ht2
    rw [hdet1 t₁ h1l h1u ht1, hdet1 t₂ h2l h2u ht2]
    exact (cfac_eq_iff.1 (ht1.trans ht2.symm)) (k - (j - i)) (by omega)
  have hsame2 : ∀ t₁ t₂, j ≤ t₁ → t₁ < i + n → j ≤ t₂ → t₂ < i + n →
      cfac f t₁ k = v → cfac f t₂ k = v → f (t₁ + k) = f (t₂ + k) := by
    intro t₁ t₂ h1l h1u h2l h2u ht1 ht2
    rw [hdet2 t₁ h1l h1u ht1, hdet2 t₂ h2l h2u ht2]
    exact (cfac_eq_iff.1 (ht1.trans ht2.symm)) (k - (i + n - j)) (by omega)
  by_cases ha_lt : a < j
  · by_cases hb_lt : b < j
    · exact hneV (hsame1 a b ha_range.1 ha_lt hb_range.1 hb_lt ha hb)
    · have h := interlaced_occurrences hn hf hk1 hk2 (by omega : i < a) ha_lt (by omega : j < b) hb_range.2
        (hi.trans hj.symm) (ha.trans hb.symm)
      rcases h with h1 | h2
      · exact hneU h1
      · exact hneV h2
  · by_cases hb_lt : b < j
    · have h := interlaced_occurrences hn hf hk1 hk2 (by omega : i < b) hb_lt (by omega : j < a) ha_range.2
        (hi.trans hj.symm) (hb.trans ha.symm)
      rcases h with h1 | h2
      · exact hneU h1
      · exact hneV h2.symm
    · exact hneV (hsame2 a b (by omega) ha_range.2 (by omega) hb_range.2 ha hb)

-- Minimal period data for a Type II special factor
lemma typeII_period_data {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    {u : List Bool} (hsp : u ∈ specials n f k) (hnt : ¬ IsTypeI n f k u) :
    ∃ r l, 0 < l ∧ l ≤ n - k - 1 ∧ k + l ≤ r + 1 ∧
      cfac f (r + 1 - k) k = u ∧
      HasPeriodOn f (r + 1 - k - l) (k + l) l ∧
      f (r + 1) ≠ f (r + 1 - l) := by
  rcases typeII_of_not_typeI hn hf hk1 hk2 hsp hnt with ⟨t₁, t₂, h12, hd_le, ht1, ht2, hne⟩
  set d := t₂ - t₁
  have hd_pos : 0 < d := by omega
  have hper_d : HasPeriodOn f t₁ (d + k) d := hasPeriodOn_of_cfac_eq h12 (ht1.trans ht2.symm)
  -- Pick minimal positive period l of f on [t₁, t₁ + d + k)
  classical
  have hex : ∃ p, 0 < p ∧ HasPeriodOn f t₁ (d + k) p := ⟨d, hd_pos, hper_d⟩
  set l := Nat.find hex
  have hl_spec : 0 < l ∧ HasPeriodOn f t₁ (d + k) l := Nat.find_spec hex
  have hl_le_d : l ≤ d := Nat.find_min' hex ⟨hd_pos, hper_d⟩
  have hl_dvd_d : l ∣ d := by
    have hfw := fine_wilf hl_spec.1 hd_pos hl_spec.2 hper_d (by omega)
    have hgle : l ≤ Nat.gcd l d := Nat.find_min' hex ⟨Nat.gcd_pos_of_pos_left d hl_spec.1, hfw⟩
    have hge : Nat.gcd l d ≤ l := Nat.le_of_dvd hl_spec.1 (Nat.gcd_dvd_left l d)
    have heq : Nat.gcd l d = l := by omega
    rw [← heq]; exact Nat.gcd_dvd_right l d
  -- Shift by n so r + 1 >= k + l!
  set r := t₂ + k - 1 + n
  have hper_shift : HasPeriodOn f (t₁ + n) (d + k) l := by
    intro i hi
    have h1 : t₁ + n + i + l = (t₁ + i + l) + n := by omega
    have h2 : t₁ + n + i = (t₁ + i) + n := by omega
    rw [h1, h2, hf, hf]
    exact hl_spec.2 i hi
  have hsub : HasPeriodOn f (r + 1 - k - l) (k + l) l :=
    hasPeriodOn_sub hper_shift (by omega) (by omega)
  have hfail : f (r + 1) ≠ f (r + 1 - l) := by
    obtain ⟨q, hq⟩ := hl_dvd_d
    have hq_pos : 1 ≤ q := by nlinarith
    have hstep := hasPeriodOn_mul hl_spec.2 (q - 1) k (by
      have : (q - 1) * l = d - l := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hq]
      omega)
    have hA : t₁ + k + (q - 1) * l = t₂ + k - l := by
      have : (q - 1) * l = d - l := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hq]
      omega
    rw [hA] at hstep
    have hB : f (r + 1) = f (t₂ + k) := by
      have : r + 1 = (t₂ + k) + n := by omega
      rw [this, hf]
    have hC : f (r + 1 - l) = f (t₂ + k - l) := by
      have : r + 1 - l = (t₂ + k - l) + n := by omega
      rw [this, hf]
    rw [hB, hC, hstep]
    exact hne.symm
  refine ⟨r, l, hl_spec.1, by omega, by omega, ?_, hsub, hfail⟩
  have hidx : r + 1 - k = t₂ + n := by omega
  rw [hidx, cfac_periodic hf, ht2]

-- Separation between two Type II ends
lemma typeII_sep {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k r₁ l₁ r₂ l₂ : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    (hr12 : r₁ < r₂)
    (hl1_pos : 0 < l₁) (hl1_le : l₁ ≤ n - k - 1) (hr1_ge : k + l₁ ≤ r₁ + 1)
    (hl2_pos : 0 < l₂) (hl2_le : l₂ ≤ n - k - 1) (hr2_ge : k + l₂ ≤ r₂ + 1)
    (hper1 : HasPeriodOn f (r₁ + 1 - k - l₁) (k + l₁) l₁)
    (hper2 : HasPeriodOn f (r₂ + 1 - k - l₂) (k + l₂) l₂)
    (hfail1 : f (r₁ + 1) ≠ f (r₁ + 1 - l₁)) :
    k - l₁ + Nat.gcd l₁ l₂ + 1 ≤ r₂ - r₁ := by
  by_contra hlt
  push Not at hlt
  set g := Nat.gcd l₁ l₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₂ hl1_pos
  have hg_le1 : g ≤ l₁ := Nat.le_of_dvd hl1_pos (Nat.gcd_dvd_left l₁ l₂)
  have hg_le2 : g ≤ l₂ := Nat.le_of_dvd hl2_pos (Nat.gcd_dvd_right l₁ l₂)
  have hl_lt_k : l₁ < k ∧ l₂ < k := by omega
  set a := max (r₁ + 1 - k - l₁) (r₂ + 1 - k - l₂)
  set m := r₁ + 1 - a
  have hm_ge : l₁ + l₂ - g ≤ m := by omega
  have h1 : HasPeriodOn f a m l₁ := hasPeriodOn_sub hper1 (by omega) (by omega)
  have h2 : HasPeriodOn f a m l₂ := hasPeriodOn_sub hper2 (by omega) (by omega)
  have hg : HasPeriodOn f a m g := fine_wilf hl1_pos hl2_pos h1 h2 hm_ge
  have hB_g : HasPeriodOn f (r₂ + 1 - k - l₂) (k + l₂) g :=
    extend_period_div hl2_pos hg_pos (Nat.gcd_dvd_right l₁ l₂) hper2 (by omega) (by omega)
      (hasPeriodOn_sub hg (le_refl a) (by omega))
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_left l₁ l₂
  have hstep := hasPeriodOn_mul hB_g q (r₁ + 1 - l₁ - (r₂ + 1 - k - l₂)) (by
    rw [Nat.mul_comm, ← hq]; omega)
  have hA : r₂ + 1 - k - l₂ + (r₁ + 1 - l₁ - (r₂ + 1 - k - l₂)) + q * g = r₁ + 1 := by
    rw [Nat.mul_comm, ← hq]; omega
  have hB : r₂ + 1 - k - l₂ + (r₁ + 1 - l₁ - (r₂ + 1 - k - l₂)) = r₁ + 1 - l₁ := by omega
  rw [hA, hB] at hstep
  exact hfail1 hstep

lemma typeII_arith {n k l₁ l₂ l₃ : ℕ}
    (hn : 11 ≤ n) (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    (h1p : 0 < l₁) (h1le : l₁ ≤ n - k - 1)
    (h2p : 0 < l₂) (h2le : l₂ ≤ n - k - 1)
    (h3p : 0 < l₃) (h3le : l₃ ≤ n - k - 1)
    (hsum : 3 * k + Nat.gcd l₁ l₂ + Nat.gcd l₂ l₃ + Nat.gcd l₃ l₁ + 3 ≤ n + l₁ + l₂ + l₃) :
    False := by
  have hg1 : 1 ≤ Nat.gcd l₁ l₂ := Nat.gcd_pos_of_pos_left l₂ h1p
  have hg2 : 1 ≤ Nat.gcd l₂ l₃ := Nat.gcd_pos_of_pos_left l₃ h2p
  have hg3 : 1 ≤ Nat.gcd l₃ l₁ := Nat.gcd_pos_of_pos_left l₁ h3p
  set M := n - k - 1
  by_cases h1M : l₁ = M
  · by_cases h2M : l₂ = M
    · have : Nat.gcd l₁ l₂ = M := by rw [h1M, h2M, Nat.gcd_self]
      omega
    · by_cases h3M : l₃ = M
      · have : Nat.gcd l₃ l₁ = M := by rw [h3M, h1M, Nat.gcd_self]
        omega
      · omega
  · by_cases h2M : l₂ = M
    · by_cases h3M : l₃ = M
      · have : Nat.gcd l₂ l₃ = M := by rw [h2M, h3M, Nat.gcd_self]
        omega
      · omega
    · omega

lemma specials_card_le_two {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1) :
    (specials n f k).card ≤ 2 := by
  by_cases hI : ∃ u, IsTypeI n f k u
  · rcases hI with ⟨u, hu⟩
    have hle1 : (specials n f k).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      rw [typeI_unique hn hf hk1 hk2 hu hv₁, typeI_unique hn hf hk1 hk2 hu hv₂]
    omega
  · by_contra hgt
    push Not at hgt
    -- Extract 3 distinct elements p₁, p₂, p₃ of specials n f k
    have h3 : ∃ p₁ ∈ specials n f k, ∃ p₂ ∈ specials n f k, ∃ p₃ ∈ specials n f k,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
      obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (by omega : 0 < (specials n f k).card)
      have hcard1 : 2 ≤ ((specials n f k).erase p₁).card := by
        rw [Finset.card_erase_of_mem hp₁]; omega
      obtain ⟨p₂, hp₂e⟩ := Finset.card_pos.1 (by omega : 0 < ((specials n f k).erase p₁).card)
      rcases Finset.mem_erase.1 hp₂e with ⟨h21, hp₂⟩
      have hcard2 : 1 ≤ (((specials n f k).erase p₁).erase p₂).card := by
        rw [Finset.card_erase_of_mem hp₂e]; omega
      obtain ⟨p₃, hp₃e⟩ := Finset.card_pos.1 (by omega : 0 < (((specials n f k).erase p₁).erase p₂).card)
      rcases Finset.mem_erase.1 hp₃e with ⟨h32, hp₃e1⟩
      rcases Finset.mem_erase.1 hp₃e1 with ⟨h31, hp₃⟩
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, Ne.symm h21, Ne.symm h31, Ne.symm h32⟩
    rcases h3 with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩
    have hn0 : 0 < n := by omega
    have hnt : ∀ u, ¬ IsTypeI n f k u := fun u hu => hI ⟨u, hu⟩
    rcases typeII_period_data hn hf hk1 hk2 hp₁ (hnt p₁) with ⟨R₁, L₁, hL1_pos, hL1_le, _, hR1_u, hper1, hfail1⟩
    rcases typeII_period_data hn hf hk1 hk2 hp₂ (hnt p₂) with ⟨R₂, L₂, hL2_pos, hL2_le, _, hR2_u, hper2, hfail2⟩
    rcases typeII_period_data hn hf hk1 hk2 hp₃ (hnt p₃) with ⟨R₃, L₃, hL3_pos, hL3_le, _, hR3_u, hper3, hfail3⟩
    -- Helper to shift any end R to r' = (R % n) + 2*n while preserving HasPeriodOn and fail
    have hnorm : ∀ R L p, 0 < L → L ≤ n - k - 1 → k + L ≤ R + 1 →
        cfac f (R + 1 - k) k = p →
        HasPeriodOn f (R + 1 - k - L) (k + L) L →
        f (R + 1) ≠ f (R + 1 - L) →
        HasPeriodOn f (R % n + 2 * n + 1 - k - L) (k + L) L ∧
        f (R % n + 2 * n + 1) ≠ f (R % n + 2 * n + 1 - L) ∧
        cfac f (R % n + 2 * n + 1 - k) k = p := by
      intro R L p hLpos hLle hRge hRu hper hfail
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hA : f (R % n + 2 * n + 1 - k - L + i + L) = f (R + 1 - k - L + i + L) := by
          apply periodic_of_mod_eq hn0 hf
          have h1 : R % n + 2 * n + 1 - k - L + i + L = (R % n + (2 * n + 1 + i - k)) := by omega
          have h2 : R + 1 - k - L + i + L = R + (2 * n + 1 + i - k) - 2 * n := by omega
          have h3 : (R + 1 - k - L + i + L) + 2 * n = R + (2 * n + 1 + i - k) := by omega
          have h4 : ((R + 1 - k - L + i + L) + 2 * n) % n = (R + 1 - k - L + i + L) % n := by
            have : (R + 1 - k - L + i + L) + 2 * n = (R + 1 - k - L + i + L) + n + n := by omega
            rw [this, Nat.add_mod_right, Nat.add_mod_right]
          rw [← h4, h3, h1, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        have hB : f (R % n + 2 * n + 1 - k - L + i) = f (R + 1 - k - L + i) := by
          apply periodic_of_mod_eq hn0 hf
          have h1 : R % n + 2 * n + 1 - k - L + i = R % n + (2 * n + 1 + i - k - L) := by omega
          have h3 : (R + 1 - k - L + i) + 2 * n = R + (2 * n + 1 + i - k - L) := by omega
          have h4 : ((R + 1 - k - L + i) + 2 * n) % n = (R + 1 - k - L + i) % n := by
            have : (R + 1 - k - L + i) + 2 * n = (R + 1 - k - L + i) + n + n := by omega
            rw [this, Nat.add_mod_right, Nat.add_mod_right]
          rw [← h4, h3, h1, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        rw [hA, hB]; exact hper i hi
      · have hA : f (R % n + 2 * n + 1) = f (R + 1) := by
          apply periodic_of_mod_eq hn0 hf
          have : R % n + 2 * n + 1 = (R % n + 1) + n + n := by omega
          rw [this, Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        have hB : f (R % n + 2 * n + 1 - L) = f (R + 1 - L) := by
          apply periodic_of_mod_eq hn0 hf
          have h1 : R % n + 2 * n + 1 - L = R % n + (2 * n + 1 - L) := by omega
          have h3 : (R + 1 - L) + 2 * n = R + (2 * n + 1 - L) := by omega
          have h4 : ((R + 1 - L) + 2 * n) % n = (R + 1 - L) % n := by
            have : (R + 1 - L) + 2 * n = (R + 1 - L) + n + n := by omega
            rw [this, Nat.add_mod_right, Nat.add_mod_right]
          rw [← h4, h3, h1, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        rwa [hA, hB]
      · rw [← hRu, cfac_eq_iff]
        intro j _
        apply periodic_of_mod_eq hn0 hf
        have h1 : R % n + 2 * n + 1 - k + j = R % n + (2 * n + 1 + j - k) := by omega
        have h3 : (R + 1 - k + j) + 2 * n = R + (2 * n + 1 + j - k) := by omega
        have h4 : ((R + 1 - k + j) + 2 * n) % n = (R + 1 - k + j) % n := by
          have : (R + 1 - k + j) + 2 * n = (R + 1 - k + j) + n + n := by omega
          rw [this, Nat.add_mod_right, Nat.add_mod_right]
        rw [← h4, h3, h1, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
    -- Apply hnorm to get normalized positions aᵢ = Rᵢ % n + 2*n in [2*n, 3*n), pairwise distinct!
    set a₁ := R₁ % n + 2 * n
    set a₂ := R₂ % n + 2 * n
    set a₃ := R₃ % n + 2 * n
    obtain ⟨hp1', hf1', hu1'⟩ := hnorm R₁ L₁ p₁ hL1_pos hL1_le (by omega) hR1_u hper1 hfail1
    obtain ⟨hp2', hf2', hu2'⟩ := hnorm R₂ L₂ p₂ hL2_pos hL2_le (by omega) hR2_u hper2 hfail2
    obtain ⟨hp3', hf3', hu3'⟩ := hnorm R₃ L₃ p₃ hL3_pos hL3_le (by omega) hR3_u hper3 hfail3
    have ha12 : a₁ ≠ a₂ := by intro h; dsimp only [a₁, a₂] at h; rw [h] at hu1'; exact h12 (hu1'.symm.trans hu2')
    have ha13 : a₁ ≠ a₃ := by intro h; dsimp only [a₁, a₃] at h; rw [h] at hu1'; exact h13 (hu1'.symm.trans hu3')
    have ha23 : a₂ ≠ a₃ := by intro h; dsimp only [a₂, a₃] at h; rw [h] at hu2'; exact h23 (hu2'.symm.trans hu3')
    -- Given any ordered triple (r₁ < r₂ < r₃ < r₁ + n), derive contradiction!
    have hcontra : ∀ r₁ l₁ r₂ l₂ r₃ l₃,
        r₁ < r₂ → r₂ < r₃ → r₃ < r₁ + n →
        0 < l₁ → l₁ ≤ n - k - 1 → k + l₁ ≤ r₁ + 1 →
        0 < l₂ → l₂ ≤ n - k - 1 → k + l₂ ≤ r₂ + 1 →
        0 < l₃ → l₃ ≤ n - k - 1 → k + l₃ ≤ r₃ + 1 →
        HasPeriodOn f (r₁ + 1 - k - l₁) (k + l₁) l₁ → f (r₁ + 1) ≠ f (r₁ + 1 - l₁) →
        HasPeriodOn f (r₂ + 1 - k - l₂) (k + l₂) l₂ → f (r₂ + 1) ≠ f (r₂ + 1 - l₂) →
        HasPeriodOn f (r₃ + 1 - k - l₃) (k + l₃) l₃ → f (r₃ + 1) ≠ f (r₃ + 1 - l₃) →
        False := by
      intro r₁ l₁ r₂ l₂ r₃ l₃ h12' h23' h31' h1p h1le h1ge h2p h2le h2ge h3p h3le h3ge
        hp1'' hf1'' hp2'' hf2'' hp3'' hf3''
      have hsep1 := typeII_sep hn hf hk1 hk2 h12' h1p h1le h1ge h2p h2le h2ge hp1'' hp2'' hf1''
      have hsep2 := typeII_sep hn hf hk1 hk2 h23' h2p h2le h2ge h3p h3le h3ge hp2'' hp3'' hf2''
      have hp1_n : HasPeriodOn f (r₁ + n + 1 - k - l₁) (k + l₁) l₁ := by
        intro i hi
        have hA : r₁ + n + 1 - k - l₁ + i + l₁ = (r₁ + 1 - k - l₁ + i + l₁) + n := by omega
        have hB : r₁ + n + 1 - k - l₁ + i = (r₁ + 1 - k - l₁ + i) + n := by omega
        rw [hA, hB, hf, hf]; exact hp1'' i hi
      have hsep3 := typeII_sep hn hf hk1 hk2 h31' h3p h3le h3ge h1p h1le (by omega) hp3'' hp1_n hf3''
      have hsum : 3 * k + Nat.gcd l₁ l₂ + Nat.gcd l₂ l₃ + Nat.gcd l₃ l₁ + 3 ≤ n + l₁ + l₂ + l₃ := by omega
      exact typeII_arith hn hk1 hk2 h1p h1le h2p h2le h3p h3le hsum
    have ha_bounds : 2 * n ≤ a₁ ∧ a₁ < 3 * n ∧ 2 * n ≤ a₂ ∧ a₂ < 3 * n ∧ 2 * n ≤ a₃ ∧ a₃ < 3 * n := by
      have h1 := Nat.mod_lt R₁ hn0; have h2 := Nat.mod_lt R₂ hn0; have h3 := Nat.mod_lt R₃ hn0
      omega
    rcases lt_or_gt_of_ne ha12 with h_12 | h_21
    · rcases lt_or_gt_of_ne ha23 with h_23 | h_32
      · exact hcontra a₁ L₁ a₂ L₂ a₃ L₃ h_12 h_23 (by omega) hL1_pos hL1_le (by omega)
          hL2_pos hL2_le (by omega) hL3_pos hL3_le (by omega) hp1' hf1' hp2' hf2' hp3' hf3'
      · rcases lt_or_gt_of_ne ha13 with h_13 | h_31
        · exact hcontra a₁ L₁ a₃ L₃ a₂ L₂ h_13 h_32 (by omega) hL1_pos hL1_le (by omega)
            hL3_pos hL3_le (by omega) hL2_pos hL2_le (by omega) hp1' hf1' hp3' hf3' hp2' hf2'
        · exact hcontra a₃ L₃ a₁ L₁ a₂ L₂ h_31 h_12 (by omega) hL3_pos hL3_le (by omega)
            hL1_pos hL1_le (by omega) hL2_pos hL2_le (by omega) hp3' hf3' hp1' hf1' hp2' hf2'
    · rcases lt_or_gt_of_ne ha13 with h_13 | h_31
      · exact hcontra a₂ L₂ a₁ L₁ a₃ L₃ h_21 h_13 (by omega) hL2_pos hL2_le (by omega)
          hL1_pos hL1_le (by omega) hL3_pos hL3_le (by omega) hp2' hf2' hp1' hf1' hp3' hf3'
      · rcases lt_or_gt_of_ne ha23 with h_23 | h_32
        · exact hcontra a₂ L₂ a₃ L₃ a₁ L₁ h_23 h_31 (by omega) hL2_pos hL2_le (by omega)
            hL3_pos hL3_le (by omega) hL1_pos hL1_le (by omega) hp2' hf2' hp3' hf3' hp1' hf1'
        · exact hcontra a₃ L₃ a₂ L₂ a₁ L₁ h_32 h_21 (by omega) hL3_pos hL3_le (by omega)
            hL2_pos hL2_le (by omega) hL1_pos hL1_le (by omega) hp3' hf3' hp2' hf2' hp1' hf1'

-- Section H: Reversal-closed factor set implies conjugate to reverse

-- Universal forced-walk lemma: if facs n g (k+1) = facs n f (k+1) and a path avoids specials in its interior,
-- then g must follow the exact same sequence of letters and length-k factors as f!
lemma forced_walk {n : ℕ} (hn : 0 < n) {f g : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hg : ∀ t, g (t + n) = g t)
    {k : ℕ} (hfac : facs n g (k + 1) = facs n f (k + 1))
    {p j h : ℕ} (hstart : cfac g j k = cfac f p k)
    (hfirst : 0 < h → g (j + k) = f (p + k))
    (havoid : ∀ d, 0 < d → d < h → cfac f (p + d) k ∉ specials n f k) :
    (∀ d ≤ h, cfac g (j + d) k = cfac f (p + d) k) ∧
    (∀ d < h, g (j + k + d) = f (p + k + d)) := by
  have hstep_fac : ∀ d < h, cfac g (j + d) k = cfac f (p + d) k → g (j + k + d) = f (p + k + d) := by
    intro d hd heq
    by_cases hd0 : d = 0
    · subst hd0; simpa using hfirst (by omega)
    · have hmem_g : cfac g (j + d) (k + 1) ∈ facs n f (k + 1) := by
        rw [← hfac]; exact cfac_mem_facs hn hg (j + d) (k + 1)
      rcases (mem_facs_iff hn hf).1 hmem_g with ⟨q, hq⟩
      have hqk : cfac f q k = cfac f (p + d) k := by
        have := congrArg (List.take k) hq
        rw [cfac_take _ _ _ _ (by omega), cfac_take _ _ _ _ (by omega)] at this
        exact this.trans heq
      have hqext : f (q + k) = g (j + d + k) := by
        have := congrArg (List.drop k) hq
        rw [cfac_drop _ _ _ _ (by omega), cfac_drop _ _ _ _ (by omega)] at this
        simpa [cfac] using this
      have huniq := unique_right_ext hn hf (havoid d (by omega) hd) hqk rfl
      have hA : j + k + d = j + d + k := by omega
      have hB : p + k + d = p + d + k := by omega
      rw [hA, ← hqext, huniq, ← hB]
  have hmain : ∀ d ≤ h, cfac g (j + d) k = cfac f (p + d) k := by
    intro d
    induction d with
    | zero => intro _; simpa using hstart
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hnext := hstep_fac d (by omega) ih'
      rw [cfac_eq_iff] at ih' ⊢
      intro t ht
      by_cases ht1 : t + 1 < k
      · have := ih' (t + 1) ht1
        have hA : j + (d + 1) + t = j + d + (t + 1) := by omega
        have hB : p + (d + 1) + t = p + d + (t + 1) := by omega
        rwa [hA, hB]
      · have hA : j + (d + 1) + t = j + k + d := by omega
        have hB : p + (d + 1) + t = p + k + d := by omega
        rw [hA, hB]; exact hnext
  exact ⟨hmain, fun d hd => hstep_fac d hd (hmain d (by omega))⟩

lemma revF_primitive {n : ℕ} (hn : 0 < n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    (hprim : IsPrimitive n f) : IsPrimitive n (revF n f) := by
  intro d hd0 hdn
  rcases hprim d hd0 hdn with ⟨t, ht⟩
  refine ⟨n - 1 - (t + d) % n, ?_⟩
  simp only [revF]
  have hlt : (t + d) % n < n := Nat.mod_lt _ hn
  have h1 : (n - 1 - (t + d) % n) % n = n - 1 - (t + d) % n := Nat.mod_eq_of_lt (by omega)
  have hA : n - 1 - (n - 1 - (t + d) % n) % n = (t + d) % n := by rw [h1]; omega
  rw [hA, periodic_mod hn hf]
  have hB : f (n - 1 - (n - 1 - (t + d) % n + d) % n) = f t := by
    apply periodic_of_mod_eq hn hf
    have hlt2 : (n - 1 - (t + d) % n + d) % n < n := Nat.mod_lt _ hn
    have hsum : ((n - 1 - (n - 1 - (t + d) % n + d) % n) + (n - 1 - (t + d) % n + d)) % n = (n - 1) % n := by
      have hsub : (n - 1 - (n - 1 - (t + d) % n + d) % n) + (n - 1 - (t + d) % n + d) % n = n - 1 := by omega
      rw [← Nat.add_mod_mod, hsub]
    have hsum2 : (t + (n - 1 - (t + d) % n + d)) % n = (n - 1) % n := by
      have h3 : (t + d) % n + (n - 1 - (t + d) % n) = n - 1 := by omega
      have h4 : (t + (n - 1 - (t + d) % n + d)) % n = ((t + d) + (n - 1 - (t + d) % n)) % n := by
        congr 1; omega
      rw [h4, ← Nat.mod_add_mod, h3]
    set A := (n - 1 - (n - 1 - (t + d) % n + d) % n) % n
    set B := t % n
    set C := (n - 1 - (t + d) % n + d) % n
    have heq : (A + C) % n = (B + C) % n := by
      rw [← Nat.add_mod, ← Nat.add_mod, hsum, hsum2]
    have hA' : A < n := Nat.mod_lt _ hn
    have hB' : B < n := Nat.mod_lt _ hn
    have hC' : C < n := Nat.mod_lt _ hn
    by_cases hAC : A + C < n <;> by_cases hBC : B + C < n
    · rw [Nat.mod_eq_of_lt hAC, Nat.mod_eq_of_lt hBC] at heq; omega
    · rw [Nat.mod_eq_of_lt hAC, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hBC] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  rw [hB]
  exact ht.symm

lemma facs_k_eq_of_facs_succ_eq {n : ℕ} (hn : 0 < n) {f g : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hg : ∀ t, g (t + n) = g t)
    {k : ℕ} (hfac : facs n g (k + 1) = facs n f (k + 1)) :
    facs n g k = facs n f k := by
  ext u
  simp only [mem_facs_iff hn hg, mem_facs_iff hn hf]
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : cfac g i (k + 1) ∈ facs n f (k + 1) := by
      rw [← hfac]; exact cfac_mem_facs hn hg i (k + 1)
    rcases (mem_facs_iff hn hf).1 hmem with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have := congrArg (List.take k) hj
    rw [cfac_take _ _ (k + 1) k (by omega), cfac_take _ _ (k + 1) k (by omega)] at this
    exact this
  · rintro ⟨i, rfl⟩
    have hmem : cfac f i (k + 1) ∈ facs n g (k + 1) := by
      rw [hfac]; exact cfac_mem_facs hn hf i (k + 1)
    rcases (mem_facs_iff hn hg).1 hmem with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have := congrArg (List.take k) hj
    rw [cfac_take _ _ (k + 1) k (by omega), cfac_take _ _ (k + 1) k (by omega)] at this
    exact this

lemma conj_of_cfac_n_eq {n : ℕ} (hn : 0 < n) {f g : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hg : ∀ t, g (t + n) = g t)
    {i j : ℕ} (heq : cfac g i n = cfac f j n) :
    ∃ s, ∀ t, g t = f (t + s) := by
  rw [cfac_eq_iff] at heq
  refine ⟨j + n - i % n, ?_⟩
  intro t
  set r := (t + n - i % n) % n
  have hr : r < n := Nat.mod_lt _ hn
  have h1 := heq r hr
  have hA : g (i + r) = g t := by
    apply periodic_of_mod_eq hn hg
    have hi : i % n < n := Nat.mod_lt i hn
    have hsum : (i % n + (t + n - i % n)) % n = t % n := by
      have : i % n + (t + n - i % n) = t + n := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl]
    simpa [r, Nat.add_mod] using hsum
  have hB : f (j + r) = f (t + (j + n - i % n)) := by
    apply periodic_of_mod_eq hn hf
    have hi : i % n < n := Nat.mod_lt i hn
    have : j + (t + n - i % n) = t + (j + n - i % n) := by omega
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod, this]
  rw [← hA, ← hB, h1]

lemma cfac_snoc_eq_append {f : ℕ → Bool} {i k : ℕ} {u : List Bool} {b : Bool}
    (hu : u.length = k) (h : cfac f i (k + 1) = u ++ [b]) :
    cfac f i k = u ∧ f (i + k) = b := by
  rw [cfac_snoc] at h
  refine ⟨?_, ?_⟩
  · have := congrArg (List.take k) h
    simpa [List.take_append_of_le_length, cfac_length, hu] using this
  · have := congrArg (List.drop k) h
    simpa [List.drop_append_of_le_length, cfac_length, hu] using this

-- Case 0: 0 special factors
lemma conj_of_zero_specials {n : ℕ} (hn : 0 < n) {f g : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hg : ∀ t, g (t + n) = g t)
    {k : ℕ} (hk : 1 ≤ k) (hfac : facs n g (k + 1) = facs n f (k + 1))
    (h0 : specials n f k = ∅) :
    ∃ s, ∀ t, g t = f (t + s) := by
  have hfac_k := facs_k_eq_of_facs_succ_eq hn hf hg hfac
  have hmem : cfac g 0 k ∈ facs n f k := by
    rw [← hfac_k]; exact cfac_mem_facs hn hg 0 k
  rcases (mem_facs_iff hn hf).1 hmem with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  intro t
  have hfw := forced_walk hn hf hg hfac (p := s) (j := 0) (h := t) hs.symm
    (fun _ => by
      have hmem1 : cfac g 0 (k + 1) ∈ facs n f (k + 1) := by
        rw [← hfac]; exact cfac_mem_facs hn hg 0 (k + 1)
      rcases (mem_facs_iff hn hf).1 hmem1 with ⟨q, hq⟩
      have hqk : cfac f q k = cfac f s k := by
        have := congrArg (List.take k) hq
        rw [cfac_take _ _ (k + 1) k (by omega), cfac_take _ _ (k + 1) k (by omega)] at this
        exact this.trans hs.symm
      have hqext : f (q + k) = g (0 + k) := by
        have := congrArg (List.drop k) hq
        rw [cfac_drop _ _ (k + 1) k (by omega), cfac_drop _ _ (k + 1) k (by omega)] at this
        simpa [cfac] using this
      have huniq := unique_right_ext hn hf (by rw [h0]; simp) hqk rfl
      simpa using hqext.symm.trans huniq)
    (fun d _ _ => by rw [h0]; simp)
  have hwalk_t := hfw.1 t le_rfl
  have h00 := (cfac_eq_iff.1 hwalk_t) 0 (by omega)
  simpa [Nat.add_comm] using h00

-- Case 1: 1 special factor
lemma conj_of_one_special {n : ℕ} (hn : 11 ≤ n) {f g : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hg : ∀ t, g (t + n) = g t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    (hfac : facs n g (k + 1) = facs n f (k + 1))
    {u : List Bool} (h1 : specials n f k = {u}) :
    ∃ s, ∀ t, g t = f (t + s) := by
  classical
  have hn0 : 0 < n := by omega
  have hu_sp : u ∈ specials n f k := by rw [h1]; simp
  -- For each b : Bool, pick p b where cfac f (p b) k = u and f (p b + k) = b,
  -- and h b = first positive return time to u!
  have hex_p : ∀ b : Bool, ∃ p, cfac f p k = u ∧ f (p + k) = b := by
    intro b
    have hmem : u ++ [b] ∈ facs n f (k + 1) := by
      have hfsp := (Finset.mem_filter.1 hu_sp).2
      cases b
      · exact hfsp.1
      · exact hfsp.2
    rcases (mem_facs_iff hn0 hf).1 hmem with ⟨p, hp⟩
    have hu_len : u.length = k := length_of_mem_facs (Finset.mem_filter.1 hu_sp).1
    exact ⟨p, cfac_snoc_eq_append hu_len hp⟩
  let p : Bool → ℕ := fun b => Classical.choose (hex_p b)
  have hp_spec : ∀ b, cfac f (p b) k = u ∧ f (p b + k) = b := fun b => Classical.choose_spec (hex_p b)
  have hex_h : ∀ b : Bool, ∃ d, 0 < d ∧ cfac f (p b + d) k = u := fun b =>
    ⟨n, hn0, by rw [cfac_periodic hf]; exact (hp_spec b).1⟩
  let h : Bool → ℕ := fun b => Nat.find (hex_h b)
  have hh_pos : ∀ b, 0 < h b := fun b => (Nat.find_spec (hex_h b)).1
  have hh_ret : ∀ b, cfac f (p b + h b) k = u := fun b => (Nat.find_spec (hex_h b)).2
  have hh_min : ∀ b d, 0 < d → d < h b → cfac f (p b + d) k ≠ u :=
    fun b d hd1 hd2 heq => Nat.find_min (hex_h b) hd2 ⟨hd1, heq⟩
  have hh_avoid : ∀ b d, 0 < d → d < h b → cfac f (p b + d) k ∉ specials n f k := by
    intro b d hd1 hd2 hmem
    rw [h1, Finset.mem_singleton] at hmem
    exact hh_min b d hd1 hd2 hmem
  -- Choose bBig with larger return length h bBig >= h (!bBig)
  let bBig : Bool := if h false ≥ h true then false else true
  let bSml : Bool := !bBig
  have hBig_ge : h bSml ≤ h bBig := by
    simp only [bBig, bSml]; split_ifs <;> simp_all <;> omega
  -- Fine-Wilf impossibility: h bBig + h bSml > k + 1!
  have hsum_gt : k + 1 < h bBig + h bSml := by
    by_contra hle
    push Not at hle
    have hsum_eq : h false + h true = h bBig + h bSml := by
      simp only [bBig, bSml]; split_ifs <;> simp <;> omega
    have h0le : h false ≤ k := by have := hh_pos true; omega
    have h1le : h true ≤ k := by have := hh_pos false; omega
    have hper0 : HasPeriodOn f (p false) (h false + k) (h false) := by
      have := hasPeriodOn_of_cfac_eq (i := p false) (j := p false + h false) (by have := hh_pos false; omega)
        ((hp_spec false).1.trans (hh_ret false).symm)
      simpa using this
    have hper1 : HasPeriodOn f (p true) (h true + k) (h true) := by
      have := hasPeriodOn_of_cfac_eq (i := p true) (j := p true + h true) (by have := hh_pos true; omega)
        ((hp_spec true).1.trans (hh_ret true).symm)
      simpa using this
    have hagree : ∀ t < h false + h true - Nat.gcd (h false) (h true),
        repF f (p false) (h false) t = repF f (p true) (h true) t := by
      intro t ht
      have hgcd : 1 ≤ Nat.gcd (h false) (h true) := Nat.gcd_pos_of_pos_left _ (hh_pos false)
      have htk : t < k := by omega
      rw [repF_eq_of_hasPeriod (hh_pos false) hper0 (by omega),
          repF_eq_of_hasPeriod (hh_pos true) hper1 (by omega)]
      exact (cfac_eq_iff.1 ((hp_spec false).1.trans (hp_spec true).1.symm)) t htk
    have hall := periodic_agree_eq (hh_pos false) (hh_pos true)
      (repF_periodic f (p false) (h false)) (repF_periodic f (p true) (h true)) hagree
    have hk_eq := hall k
    rw [repF_eq_of_hasPeriod (hh_pos false) hper0 (by have := hh_pos false; omega),
        repF_eq_of_hasPeriod (hh_pos true) hper1 (by have := hh_pos true; omega),
        (hp_spec false).2, (hp_spec true).2] at hk_eq
    exact Bool.false_ne_true hk_eq
  -- Now for ANY function w with facs n w (k+1) = facs n f (k+1) and period n:
  -- Show there is a starting index j₀ where cfac w (j₀ + k) n = S_big ++ S_sml^s (independent of w)!
  have hcanon : ∀ w : ℕ → Bool, (∀ t, w (t + n) = w t) → facs n w (k + 1) = facs n f (k + 1) →
      ∃ j₀, (∀ d < h bBig, w (j₀ + k + d) = f (p bBig + k + d)) ∧
        (∀ m, m * h bSml < n - h bBig →
          ∀ d < h bSml, w (j₀ + k + h bBig + m * h bSml + d) = f (p bSml + k + d)) := by
    intro w hw hfw
    -- Pick j₀ where cfac w j₀ k = u and w (j₀ + k) = bBig!
    have hmem_big : u ++ [bBig] ∈ facs n w (k + 1) := by
      rw [hfw]
      have hfsp := (Finset.mem_filter.1 hu_sp).2
      cases bBig <;> [exact hfsp.1; exact hfsp.2]
    rcases (mem_facs_iff hn0 hw).1 hmem_big with ⟨j₀, hj₀⟩
    have hu_len : u.length = k := length_of_mem_facs (Finset.mem_filter.1 hu_sp).1
    obtain ⟨hj₀_u, hj₀_b⟩ := cfac_snoc_eq_append hu_len hj₀
    -- Similarly, bSml occurs at some position in [j₀, j₀ + n)
    have hmem_sml : u ++ [bSml] ∈ facs n w (k + 1) := by
      rw [hfw]
      have hfsp := (Finset.mem_filter.1 hu_sp).2
      cases bSml <;> [exact hfsp.1; exact hfsp.2]
    rcases (mem_facs_iff hn0 hw).1 hmem_sml with ⟨js₀, hjs₀⟩
    -- Decompose [j₀, j₀ + n] into jumps between occurrences of u!
    -- Claim: at EVERY occurrence j of u in [j₀, j₀ + n), the next occurrence is j + h (w (j + k)),
    -- and there are NO occurrences of u strictly between j and j + h (w (j + k))!
    have hstep_w : ∀ j, cfac w j k = u →
        let b := w (j + k)
        cfac w (j + h b) k = u ∧
        (∀ d, 0 < d → d < h b → cfac w (j + d) k ≠ u) ∧
        (∀ d < h b, w (j + k + d) = f (p b + k + d)) := by
      intro j hj
      set b := w (j + k)
      have hfw_walk := forced_walk hn0 hf hw hfw (hj.trans (hp_spec b).1.symm)
        (fun _ => (hp_spec b).2.symm) (hh_avoid b)
      refine ⟨(hfw_walk.1 (h b) le_rfl).trans (hh_ret b), ?_, hfw_walk.2⟩
      intro d hd1 hd2 heq
      exact hh_min b d hd1 hd2 ((hfw_walk.1 d (by omega)).symm.trans heq)
    -- Therefore, starting from j₀, define the sequence of jump positions pos(m) until reaching j₀ + n!
    -- Wait: even simpler! Prove by strong induction on (j₀ + n - j) that for any j with j₀ ≤ j ≤ j₀ + n and cfac w j k = u,
    -- there exist r, s such that r * h bBig + s * h bSml = j₀ + n - j, with r >= 1 if w (j + k) = bBig and s >= 1 if bSml occurs in [j, j₀ + n)!
    have hdecomp : ∀ D j, j₀ + n - j = D → j ≤ j₀ + n → cfac w j k = u →
        ∃ r s, r * h bBig + s * h bSml = D ∧
          (j < j₀ + n → w (j + k) = bBig → 1 ≤ r) ∧
          (∀ x, j ≤ x → x < j₀ + n → cfac w x k = u → w (x + k) = bSml → 1 ≤ s) := by
      intro D
      induction D using Nat.strong_induction_on with
      | _ D ih =>
        intro j hD hle hju
        by_cases hD0 : D = 0
        · exact ⟨0, 0, by omega, by omega, fun x hx1 hx2 => by omega⟩
        · obtain ⟨hret, hno, _⟩ := hstep_w j hju
          set b := w (j + k)
          have hj_next_le : j + h b ≤ j₀ + n := by
            by_contra hgt
            push Not at hgt
            have := hno (j₀ + n - j) (by omega) (by omega)
            have hA : j + (j₀ + n - j) = j₀ + n := by omega
            rw [hA, cfac_periodic hw] at this
            exact this hj₀_u
          have hD' : j₀ + n - (j + h b) < D := by have := hh_pos b; omega
          obtain ⟨r', s', hsum', hr', hs'⟩ := ih (j₀ + n - (j + h b)) hD' (j + h b) rfl hj_next_le hret
          by_cases hbb : b = bBig
          · refine ⟨r' + 1, s', ?_, by omega, ?_⟩
            · rw [hbb] at hsum' hj_next_le; rw [Nat.add_mul, Nat.one_mul]; omega
            · intro x hx1 hx2 hxu hxb
              have hx_ge : j + h b ≤ x := by
                by_contra hlt
                push Not at hlt
                by_cases hxj : x = j
                · subst hxj; exact absurd (hxb.symm.trans hbb) (by simp [bSml])
                · exact hno (x - j) (by omega) (by omega) (by rwa [show j + (x - j) = x by omega])
              exact hs' x hx_ge hx2 hxu hxb
          · have hbs : b = bSml := bool_eq_not_of_ne hbb
            refine ⟨r', s' + 1, ?_, fun _ hwb => absurd hwb hbb, fun _ _ _ _ _ => by omega⟩
            rw [hbs] at hsum' hj_next_le; rw [Nat.add_mul, Nat.one_mul]; omega
    -- First step from j₀ takes bBig; prove that EVERY subsequent occurrence j in [j₀ + h bBig, j₀ + n) MUST take bSml!
    obtain ⟨hret0, hno0, hwalk0⟩ := hstep_w j₀ hj₀_u
    rw [hj₀_b] at hret0 hno0 hwalk0
    have hfirst_le : j₀ + h bBig ≤ j₀ + n := by
      by_contra hgt; push Not at hgt
      have := hno0 n hn0 (by omega)
      rw [cfac_periodic hw] at this; exact this hj₀_u
    -- Show bSml occurs at some x ∈ [j₀, j₀ + n)
    have hex_sml_in : ∃ x, j₀ ≤ x ∧ x < j₀ + n ∧ cfac w x k = u ∧ w (x + k) = bSml := by
      let x := j₀ + (js₀ + n - j₀ % n) % n
      have hx_mod : x % n = js₀ % n := by
        simp only [x]
        have hjlt : j₀ % n < n := Nat.mod_lt j₀ hn0
        have h1 : (j₀ % n + (js₀ + n - j₀ % n)) % n = js₀ % n := by
          have : j₀ % n + (js₀ + n - j₀ % n) = js₀ + n := by omega
          rw [this, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        simpa [Nat.add_mod] using h1
      obtain ⟨hjs_u, hjs_b⟩ := cfac_snoc_eq_append hu_len hjs₀
      refine ⟨x, Nat.le_add_right _ _, by have := Nat.mod_lt (js₀ + n - j₀ % n) hn0; omega, ?_, ?_⟩
      · rw [← cfac_mod hn0 hw, hx_mod, cfac_mod hn0 hw, hjs_u]
      · have : w (x + k) = w (js₀ + k) := periodic_of_mod_eq hn0 hw (by rw [Nat.add_mod, hx_mod, ← Nat.add_mod])
        rw [this, hjs_b]
    -- Show NO occurrence in [j₀ + h bBig, j₀ + n) takes bBig!
    have hno_second_big : ∀ j, j₀ + h bBig ≤ j → j < j₀ + n → cfac w j k = u → w (j + k) = bSml := by
      intro j hj1 hj2 hju
      by_contra hne
      have hjb : w (j + k) = bBig := bool_eq_of_ne_not hne
      -- Decompose [j₀ + h bBig, j] and [j, j₀ + n], Wait: simpler! Decompose [j₀, j₀ + n] tracking j!
      -- Even simpler: decompose [j₀ + h bBig, j₀ + n] gives r₂ * h bBig + s₂ * h bSml = n - h bBig,
      -- and if j takes bBig then by decomposing [j₀ + h bBig, j] and [j, j₀ + n] we get >= 2*h bBig + h bSml <= n!
      -- Let's prove r₁ * h bBig + s₁ * h bSml = j - (j₀ + h bBig) directly using the same induction!
      have hseg : ∀ D a b_end, b_end - a = D → a ≤ b_end → b_end ≤ j₀ + n →
          cfac w a k = u → cfac w b_end k = u →
          ∃ r s, r * h bBig + s * h bSml = D ∧
            (a < b_end → w (a + k) = bBig → 1 ≤ r) ∧
            (∀ x, a ≤ x → x < b_end → cfac w x k = u → w (x + k) = bSml → 1 ≤ s) := by
        intro D
        induction D using Nat.strong_induction_on with
        | _ D ih =>
          intro a b_end hD hab hbn hau hbu
          by_cases hD0 : D = 0
          · exact ⟨0, 0, by omega, by omega, fun x hx1 hx2 => by omega⟩
          · obtain ⟨hret, hno, _⟩ := hstep_w a hau
            set bc := w (a + k)
            have ha_le : a + h bc ≤ b_end := by
              by_contra hgt; push Not at hgt
              exact hno (b_end - a) (by omega) (by omega) (by rwa [show a + (b_end - a) = b_end by omega])
            obtain ⟨r', s', hsum', _, hs'⟩ := ih (b_end - (a + h bc)) (by have := hh_pos bc; omega)
              (a + h bc) b_end rfl ha_le hbn hret hbu
            by_cases hbb : bc = bBig
            · refine ⟨r' + 1, s', ?_, by omega, ?_⟩
              · rw [hbb] at hsum' ha_le; rw [Nat.add_mul, Nat.one_mul]; omega
              · intro x hx1 hx2 hxu hxb
                have hx_ge : a + h bc ≤ x := by
                  by_contra hlt; push Not at hlt
                  by_cases hxa : x = a
                  · subst hxa; exact absurd (hxb.symm.trans hbb) (by simp [bSml])
                  · exact hno (x - a) (by omega) (by omega) (by rwa [show a + (x - a) = x by omega])
                exact hs' x hx_ge hx2 hxu hxb
            · have hbs : bc = bSml := bool_eq_not_of_ne hbb
              refine ⟨r', s' + 1, ?_, fun _ hwb => absurd hwb hbb, fun _ _ _ _ _ => by omega⟩
              rw [hbs] at hsum' ha_le; rw [Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨r1, s1, hsum1, _, hs1⟩ := hseg (j - (j₀ + h bBig)) (j₀ + h bBig) j rfl hj1 (by omega) hret0 hju
      obtain ⟨r2, s2, hsum2, hr2, hs2⟩ := hseg (j₀ + n - j) j (j₀ + n) rfl (by omega) le_rfl hju
        (by rw [cfac_periodic hw]; exact hj₀_u)
      have hr2_pos : 1 ≤ r2 := hr2 hj2 hjb
      rcases hex_sml_in with ⟨xs, hxs1, hxs2, hxsu, hxsb⟩
      have hxs_ge : j₀ + h bBig ≤ xs := by
        by_contra hlt; push Not at hlt
        by_cases hxj : xs = j₀
        · subst hxj; exact absurd (hxsb.symm.trans hj₀_b) (by simp [bSml])
        · exact hno0 (xs - j₀) (by omega) (by omega) (by rwa [show j₀ + (xs - j₀) = xs by omega])
      have hs_pos : 1 ≤ s1 + s2 := by
        by_cases hlt : xs < j
        · have := hs1 xs hxs_ge hlt hxsu hxsb; omega
        · have := hs2 xs (by omega) hxs2 hxsu hxsb; omega
      -- Now (1 + r1 + r2) * h bBig + (s1 + s2) * h bSml = n with 1 + r1 + r2 >= 2 and s1 + s2 >= 1!
      have h21 : 2 * h bBig + h bSml ≤ n := by
        have htot : (1 + r1 + r2) * h bBig + (s1 + s2) * h bSml = n := by
          have : (r1 + r2) * h bBig + (s1 + s2) * h bSml = n - h bBig := by
            have := congrArg₂ (· + ·) hsum1 hsum2; ring_nf at this ⊢; omega
          ring_nf at this ⊢; omega
        have hA : 2 * h bBig ≤ (1 + r1 + r2) * h bBig := Nat.mul_le_mul_right _ (by omega)
        have hB : h bSml ≤ (s1 + s2) * h bSml := by
          calc h bSml = 1 * h bSml := (Nat.one_mul _).symm
            _ ≤ (s1 + s2) * h bSml := Nat.mul_le_mul_right _ hs_pos
        omega
      -- Since h bSml <= h bBig, 3 * (h bBig + h bSml) <= 2 * (2 * h bBig + h bSml) <= 2 * n => h bBig + h bSml <= 2n/3 <= k + 1!
      omega
    -- By induction on m, every jump after j₀ + h bBig is h bSml and matches f (p bSml + k + d)!
    have hloop : ∀ m, m * h bSml ≤ n - h bBig →
        cfac w (j₀ + h bBig + m * h bSml) k = u := by
      intro m
      induction m with
      | zero => intro _; simpa using hret0
      | succ m ih =>
        intro hm
        have hpos_m : 0 < h bSml := hh_pos bSml
        have hm1 : m * h bSml + h bSml ≤ n - h bBig := by rw [← Nat.succ_mul]; exact hm
        have hprev : cfac w (j₀ + h bBig + m * h bSml) k = u := ih (by omega)
        have hlt : j₀ + h bBig + m * h bSml < j₀ + n := by omega
        have hwb := hno_second_big (j₀ + h bBig + m * h bSml) (by omega) hlt hprev
        obtain ⟨hret_m, _, _⟩ := hstep_w (j₀ + h bBig + m * h bSml) hprev
        rw [hwb] at hret_m
        have hidx : j₀ + h bBig + m * h bSml + h bSml = j₀ + h bBig + (m + 1) * h bSml := by ring
        rwa [← hidx]
    refine ⟨j₀, hwalk0, ?_⟩
    intro m hm d hd
    have hpos_m : 0 < h bSml := hh_pos bSml
    have hprev := hloop m (by omega)
    have hlt : j₀ + h bBig + m * h bSml < j₀ + n := by omega
    have hwb := hno_second_big (j₀ + h bBig + m * h bSml) (by omega) hlt hprev
    obtain ⟨_, _, hwm⟩ := hstep_w (j₀ + h bBig + m * h bSml) hprev
    rw [hwb] at hwm
    have hidx : j₀ + h bBig + m * h bSml + k + d = j₀ + k + h bBig + m * h bSml + d := by omega
    rw [← hidx]; exact hwm d hd
  -- Apply hcanon to both f and g!
  obtain ⟨jf, hfj1, hfj2⟩ := hcanon f hf rfl
  obtain ⟨jg, hgj1, hgj2⟩ := hcanon g hg hfac
  apply conj_of_cfac_n_eq hn0 hf hg (i := jg + k) (j := jf + k)
  rw [cfac_eq_iff]
  intro t ht
  by_cases h1t : t < h bBig
  · rw [hgj1 t h1t, hfj1 t h1t]
  · set m := (t - h bBig) / h bSml
    set d := (t - h bBig) % h bSml
    have hd_lt : d < h bSml := Nat.mod_lt _ (hh_pos bSml)
    have hdiv : m * h bSml + d = t - h bBig := div_mod_eq
    have ht_eq : t = h bBig + m * h bSml + d := by omega
    have hm_lt : m * h bSml < n - h bBig := by omega
    rw [ht_eq]
    have hA : jg + k + (h bBig + m * h bSml + d) = jg + k + h bBig + m * h bSml + d := by omega
    have hB : jf + k + (h bBig + m * h bSml + d) = jf + k + h bBig + m * h bSml + d := by omega
    rw [hA, hB, hgj2 m hm_lt d hd_lt, hfj2 m hm_lt d hd_lt]

-- Helper for Case 2: extract a small Type II cycle around special factor U avoiding V
lemma small_cycle_of_two_specials {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    {U V : List Bool} (hUV : U ≠ V) (hsp_eq : specials n f k = {U, V}) (hntU : ¬ IsTypeI n f k U) :
    ∃ p₀ c a₀, 0 < c ∧ c ≤ n - k - 1 ∧
      cfac f p₀ k = U ∧ f (p₀ + k) = a₀ ∧
      HasPeriodOn f p₀ (c + k) c ∧
      (∀ d, 0 < d → d < c → cfac f (p₀ + d) k ≠ U ∧ cfac f (p₀ + d) k ≠ V) := by
  classical
  have hn0 : 0 < n := by omega
  have hU_sp : U ∈ specials n f k := by rw [hsp_eq]; simp
  have hV_sp : V ∈ specials n f k := by rw [hsp_eq]; simp
  rcases typeII_of_not_typeI hn hf hk1 hk2 hU_sp hntU with ⟨i₁, i₂, h12, hd_le, hi1, hi2, hneU⟩
  set d := i₂ - i₁
  have hd_pos : 0 < d := by omega
  have hper_d : HasPeriodOn f i₁ (d + k) d := hasPeriodOn_of_cfac_eq h12 (hi1.trans hi2.symm)
  have hex_c : ∃ c, 0 < c ∧ HasPeriodOn f i₁ (d + k) c := ⟨d, hd_pos, hper_d⟩
  set c := Nat.find hex_c
  have hc_spec : 0 < c ∧ HasPeriodOn f i₁ (d + k) c := Nat.find_spec hex_c
  have hc_le : c ≤ d := Nat.find_min' hex_c ⟨hd_pos, hper_d⟩
  have hper_c : HasPeriodOn f i₁ (c + k) c := hasPeriodOn_sub hc_spec.2 le_rfl (by omega)
  refine ⟨i₁, c, f (i₁ + k), hc_spec.1, by omega, hi1, rfl, hper_c, ?_⟩
  intro t ht1 ht2
  constructor
  · intro heq
    have hper_t : HasPeriodOn f i₁ (t + k) t := by
      simpa using hasPeriodOn_of_cfac_eq (i := i₁) (j := i₁ + t) (by omega) (hi1.trans heq.symm)
    have htc_le : t + c - Nat.gcd t c ≤ t + k := by omega
    have hfw := fine_wilf ht1 hc_spec.1 hper_t (hasPeriodOn_sub hc_spec.2 le_rfl (by omega)) htc_le
    have hext := extend_period_div hc_spec.1 (Nat.gcd_pos_of_pos_left c ht1)
      (Nat.gcd_dvd_right t c) hc_spec.2 le_rfl (by omega)
      (hasPeriodOn_sub hfw le_rfl (by
        have : Nat.gcd t c ≤ t := Nat.le_of_dvd ht1 (Nat.gcd_dvd_left t c)
        omega))
    have hmin := Nat.find_min' hex_c ⟨Nat.gcd_pos_of_pos_left c ht1, hext⟩
    have hle_t : Nat.gcd t c ≤ t := Nat.le_of_dvd ht1 (Nat.gcd_dvd_left t c)
    omega
  · intro heq
    rcases (mem_specials_iff hn0 hf).1 hV_sp with ⟨v₁, v₂, hv₁, hv₂, hneV⟩
    have hex_v' : ∃ v₀, cfac f v₀ k = V ∧ f (v₀ + k) ≠ f (i₁ + t + k) := by
      by_cases h : f (v₁ + k) = f (i₁ + t + k)
      · exact ⟨v₂, hv₂, fun h2 => hneV (h.trans h2.symm)⟩
      · exact ⟨v₁, hv₁, h⟩
    rcases hex_v' with ⟨v₀, hv₀, hnev₀⟩
    set j' := i₁ + (v₀ + n - i₁ % n) % n
    have hj'_mod : j' % n = v₀ % n := by
      simp only [j']
      have hi_lt : i₁ % n < n := Nat.mod_lt i₁ hn0
      have h1 : (i₁ % n + (v₀ + n - i₁ % n)) % n = v₀ % n := by
        have : i₁ % n + (v₀ + n - i₁ % n) = v₀ + n := by omega
        rw [this, Nat.add_mod_right]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
      simpa [Nat.add_mod] using h1
    have hj'_lt : j' < i₁ + n := by have := Nat.mod_lt (v₀ + n - i₁ % n) hn0; omega
    have hj'_V : cfac f j' k = V := by rw [← cfac_mod hn0 hf, hj'_mod, cfac_mod hn0 hf, hv₀]
    have hj'_ne : f (j' + k) ≠ f (i₁ + t + k) := by
      have : f (j' + k) = f (v₀ + k) := periodic_of_mod_eq hn0 hf (by rw [Nat.add_mod, hj'_mod, ← Nat.add_mod])
      rwa [this]
    have hj'_gt : i₂ < j' := by
      by_contra hle
      push Not at hle
      by_cases h1' : j' = i₂
      · subst h1'; exact hUV (hi2.symm.trans hj'_V)
      · have hA : f (j' + k) = f (j' + (k - d)) := by
          have := hper_d (j' - i₁ + (k - d)) (by omega)
          have h1 : i₁ + (j' - i₁ + (k - d)) + d = j' + k := by omega
          have h2 : i₁ + (j' - i₁ + (k - d)) = j' + (k - d) := by omega
          rwa [h1, h2] at this
        have hB : f (i₁ + t + k) = f (i₁ + t + (k - d)) := by
          have := hper_d (t + (k - d)) (by omega)
          have h1 : i₁ + (t + (k - d)) + d = i₁ + t + k := by omega
          have h2 : i₁ + (t + (k - d)) = i₁ + t + (k - d) := by omega
          rwa [h1, h2] at this
        have hC : f (j' + (k - d)) = f (i₁ + t + (k - d)) :=
          (cfac_eq_iff.1 (hj'_V.trans heq.symm)) (k - d) (by omega)
        exact hj'_ne (hA.trans (hC.trans hB.symm))
    have hinter := interlaced_occurrences hn hf hk1 hk2 (by omega : i₁ < i₁ + t) (by omega : i₁ + t < i₂)
      hj'_gt hj'_lt (hi1.trans hi2.symm) (heq.trans hj'_V.symm)
    rcases hinter with hUeq | hVeq
    · exact hneU hUeq
    · exact hj'_ne hVeq.symm

-- Helper for Case 2: Fine-Wilf overlap inequality between two disjoint small cycles
lemma disjoint_cycles_overlap {f : ℕ → Bool} {k len pA pB qA cA cB dB : ℕ}
    (hcA : 0 < cA) (hcB : 0 < cB) (hdB : dB < cB)
    (hpA : HasPeriodOn f pA (cA + k) cA) (hpB : HasPeriodOn f pB (cB + k) cB)
    (hqA : cfac f qA k = cfac f pA k) (hqB : cfac f (qA + len) k = cfac f (pB + dB) k)
    (hdisj : ∀ t, cfac f (pA + t % cA) k ≠ cfac f (pB + dB) k) :
    k ≤ len + cA + cB - Nat.gcd cA cB := by
  by_contra hgt; push Not at hgt
  let rA : ℕ → Bool := fun t => repF f pA cA (len + t)
  let rB : ℕ → Bool := fun t => repF f pB cB (dB + t)
  have hrA_per : ∀ t, rA (t + cA) = rA t := by
    intro t; simp only [rA]; rw [show len + (t + cA) = (len + t) + cA by omega, repF_periodic]
  have hrB_per : ∀ t, rB (t + cB) = rB t := by
    intro t; simp only [rB]; rw [show dB + (t + cB) = (dB + t) + cB by omega, repF_periodic]
  have hagree : ∀ t < cA + cB - Nat.gcd cA cB, rA t = rB t := by
    intro t ht
    have ht_lt : t < k - len := by omega
    have h1 : rA t = f (pA + (len + t)) := repF_eq_of_hasPeriod hcA hpA (by omega)
    have h2 : rB t = f (pB + (dB + t)) := repF_eq_of_hasPeriod hcB hpB (by omega)
    rw [h1, h2]
    have hA := (cfac_eq_iff.1 hqA) (len + t) (by omega)
    have hB := (cfac_eq_iff.1 hqB) t (by omega)
    have hidx1 : qA + (len + t) = qA + len + t := by omega
    have hidx2 : pB + dB + t = pB + (dB + t) := by omega
    rw [← hA, hidx1, hB, hidx2]
  have hall := periodic_agree_eq hcA hcB hrA_per hrB_per hagree
  apply hdisj len
  rw [cfac_eq_iff]
  intro t ht
  have h1 : f (pA + len % cA + t) = rA t := by
    have hA := repF_eq_of_hasPeriod hcA hpA (t := len % cA + t) (by have := Nat.mod_lt len hcA; omega)
    have hB : pA + (len % cA + t) = pA + len % cA + t := by omega
    rw [← hB, ← hA]; simp only [rA, repF]
    congr 1; simp [Nat.add_mod]
  have h2 : f (pB + dB + t) = rB t := by
    have hA := repF_eq_of_hasPeriod hcB hpB (t := dB + t) (by omega)
    have hB : pB + (dB + t) = pB + dB + t := by omega
    rw [← hB, ← hA]
  rw [h1, h2, hall t]

-- Helper for Case 2: arithmetic uniqueness of (a, b) from overlap bounds
lemma two_cycles_counts_eq {n k c₁ c₂ len₁ len₂ m₁ m₂ af bf ag bg : ℕ}
    (hn : 11 ≤ n) (hk1 : 2 * n / 3 - 1 ≤ k)
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hm1 : len₁ ≤ m₁) (hm2 : len₂ ≤ m₂)
    (hov1 : k ≤ len₁ + c₁ + c₂ - Nat.gcd c₁ c₂)
    (hov2 : k ≤ len₂ + c₁ + c₂ - Nat.gcd c₁ c₂)
    (haf : 1 ≤ af) (hbf : 1 ≤ bf) (hag : 1 ≤ ag) (hbg : 1 ≤ bg)
    (hnf : af * c₁ + bf * c₂ + m₁ + m₂ = n)
    (hng : ag * c₁ + bg * c₂ + m₁ + m₂ = n) :
    af = ag ∧ bf = bg := by
  have h2k_gt : n < 2 * k := by omega
  have hsum_ov : n < len₁ + len₂ + 2 * c₁ + 2 * c₂ - 2 * Nat.gcd c₁ c₂ := by
    have hg_le1 : Nat.gcd c₁ c₂ ≤ c₁ := Nat.le_of_dvd hc1 (Nat.gcd_dvd_left c₁ c₂)
    have hg_le2 : Nat.gcd c₁ c₂ ≤ c₂ := Nat.le_of_dvd hc2 (Nat.gcd_dvd_right c₁ c₂)
    omega
  have hno_both2 : ∀ a b, 1 ≤ a → 1 ≤ b → a * c₁ + b * c₂ + m₁ + m₂ = n → a = 1 ∨ b = 1 := by
    intro a b ha1 hb1 hsum
    by_contra h; push Not at h
    have ha2 : 2 * c₁ ≤ a * c₁ := Nat.mul_le_mul_right c₁ (by omega)
    have hb2 : 2 * c₂ ≤ b * c₂ := Nat.mul_le_mul_right c₂ (by omega)
    omega
  have hneq_contra : ∀ a₁ b₁ a₂ b₂, 1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ a₂ → 1 ≤ b₂ →
      a₁ * c₁ + b₁ * c₂ + m₁ + m₂ = n → a₂ * c₁ + b₂ * c₂ + m₁ + m₂ = n →
      c₁ ≤ c₂ → b₁ < b₂ → False := by
    intro a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2 hn1 hn2 hc12 hlt
    have hb2_le : b₂ ≤ 2 := by
      by_contra hgt; push Not at hgt
      have h3 : 3 * c₂ ≤ b₂ * c₂ := Nat.mul_le_mul_right c₂ (by omega)
      have h1 : c₁ ≤ a₂ * c₁ := Nat.le_mul_of_pos_left c₁ ha2
      omega
    have hb2_eq : b₂ = 2 := by omega
    have hb1_eq : b₁ = 1 := by omega
    have ha2_eq : a₂ = 1 := by rcases hno_both2 a₂ b₂ ha2 hb2 hn2 with h | h <;> omega
    have hdvd : c₁ ∣ c₂ := by
      refine ⟨a₁ - 1, ?_⟩
      rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
      have : a₁ * c₁ + 1 * c₂ = 1 * c₁ + 2 * c₂ := by rw [hb1_eq] at hn1; rw [ha2_eq, hb2_eq] at hn2; omega
      omega
    have hgcd_eq : Nat.gcd c₁ c₂ = c₁ := Nat.gcd_eq_left hdvd
    rw [hgcd_eq] at hsum_ov
    rw [ha2_eq, hb2_eq] at hn2
    omega
  have hneq_contra' : ∀ a₁ b₁ a₂ b₂, 1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ a₂ → 1 ≤ b₂ →
      a₁ * c₁ + b₁ * c₂ + m₁ + m₂ = n → a₂ * c₁ + b₂ * c₂ + m₁ + m₂ = n →
      c₂ ≤ c₁ → a₁ < a₂ → False := by
    intro a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2 hn1 hn2 hc21 hlt
    have ha2_le : a₂ ≤ 2 := by
      by_contra hgt; push Not at hgt
      have h3 : 3 * c₁ ≤ a₂ * c₁ := Nat.mul_le_mul_right c₁ (by omega)
      have h1 : c₂ ≤ b₂ * c₂ := Nat.le_mul_of_pos_left c₂ hb2
      omega
    have ha2_eq : a₂ = 2 := by omega
    have ha1_eq : a₁ = 1 := by omega
    have hb2_eq : b₂ = 1 := by rcases hno_both2 a₂ b₂ ha2 hb2 hn2 with h | h <;> omega
    have hdvd : c₂ ∣ c₁ := by
      refine ⟨b₁ - 1, ?_⟩
      rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
      have : 1 * c₁ + b₁ * c₂ = 2 * c₁ + 1 * c₂ := by rw [ha1_eq] at hn1; rw [ha2_eq, hb2_eq] at hn2; omega
      omega
    have hgcd_eq : Nat.gcd c₁ c₂ = c₂ := Nat.gcd_eq_right hdvd
    rw [hgcd_eq] at hsum_ov
    rw [ha2_eq, hb2_eq] at hn2
    omega
  rcases le_total c₁ c₂ with hc12 | hc21
  · have hbeq : bf = bg := by
      rcases lt_trichotomy bf bg with hlt | heq | hgt
      · exact False.elim (hneq_contra af bf ag bg haf hbf hag hbg hnf hng hc12 hlt)
      · exact heq
      · exact False.elim (hneq_contra ag bg af bf hag hbg haf hbf hng hnf hc12 hgt)
    refine ⟨?_, hbeq⟩
    rw [hbeq] at hnf
    have : af * c₁ = ag * c₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right hc1 this
  · have haeq : af = ag := by
      rcases lt_trichotomy af ag with hlt | heq | hgt
      · exact False.elim (hneq_contra' af bf ag bg haf hbf hag hbg hnf hng hc21 hlt)
      · exact heq
      · exact False.elim (hneq_contra' ag bg af bf hag hbg haf hbf hng hnf hc21 hgt)
    refine ⟨haeq, ?_⟩
    rw [haeq] at hnf
    have : bf * c₂ = bg * c₂ := by omega
    exact Nat.eq_of_mul_eq_mul_right hc2 this

-- Case 2: 2 special factors X and T!
lemma conj_of_two_specials {n : ℕ} (hn : 11 ≤ n) {f g : ℕ → Bool}
    (hf : ∀ t, f (t + n) = f t) (hg : ∀ t, g (t + n) = g t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    (hfac : facs n g (k + 1) = facs n f (k + 1))
    {X T : List Bool} (hXT : X ≠ T) (h2 : specials n f k = {X, T}) :
    ∃ s, ∀ t, g t = f (t + s) := by
  classical
  have hn0 : 0 < n := by omega
  have hX_sp : X ∈ specials n f k := by rw [h2]; simp
  have hT_sp : T ∈ specials n f k := by rw [h2]; simp
  have hX_nt : ¬ IsTypeI n f k X := fun hI => hXT (typeI_unique hn hf hk1 hk2 hI hT_sp).symm
  have hT_nt : ¬ IsTypeI n f k T := fun hI => hXT (typeI_unique hn hf hk1 hk2 hI hX_sp)
  obtain ⟨pX, c₁, aX, hc1_pos, hc1_le, hpX_u, hpX_a, hper1, havoid1⟩ :=
    small_cycle_of_two_specials hn hf hk1 hk2 hXT h2 hX_nt
  obtain ⟨pT, c₂, aT, hc2_pos, hc2_le, hpT_u, hpT_a, hper2, havoid2⟩ :=
    small_cycle_of_two_specials hn hf hk1 hk2 hXT.symm (by rw [h2, Finset.pair_comm]) hT_nt
  -- Vertex sets of C₁ and C₂
  set C₁ := (Finset.range c₁).image (fun d => cfac f (pX + d) k)
  set C₂ := (Finset.range c₂).image (fun d => cfac f (pT + d) k)
  have hX_C1 : X ∈ C₁ := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hc1_pos, by simpa using hpX_u⟩
  have hT_C2 : T ∈ C₂ := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hc2_pos, by simpa using hpT_u⟩
  have hC1_ret : cfac f (pX + c₁) k = X := by
    rw [← hpX_u, cfac_eq_iff]
    intro t ht
    rw [show pX + c₁ + t = pX + t + c₁ by omega]
    exact hper1 t (by omega)
  have hC2_ret : cfac f (pT + c₂) k = T := by
    rw [← hpT_u, cfac_eq_iff]
    intro t ht
    rw [show pT + c₂ + t = pT + t + c₂ by omega]
    exact hper2 t (by omega)
  -- C₁ and C₂ are disjoint!
  have hC12_disj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.1 hv1 with ⟨d₁, hd1, rfl⟩
    rcases Finset.mem_image.1 hv2 with ⟨d₂, hd2, hv2eq⟩
    simp only [Finset.mem_range] at hd1 hd2
    -- Note d₁ > 0 (since X ≠ T and T doesn't appear in C₁) and d₂ > 0
    have hd1_pos : 0 < d₁ := by
      by_contra h0
      have hd10 : d₁ = 0 := by omega
      subst hd10
      simp only [Nat.add_zero] at hv2eq
      by_cases h02 : d₂ = 0
      · subst h02; simp only [Nat.add_zero] at hv2eq
        exact hXT (hpX_u.symm.trans (hv2eq.symm.trans hpT_u))
      · exact (havoid2 d₂ (by omega) hd2).2 (hv2eq.trans hpX_u)
    have hd2_pos : 0 < d₂ := by
      by_contra h0
      have hd20 : d₂ = 0 := by omega
      subst hd20
      simp only [Nat.add_zero] at hv2eq
      exact (havoid1 d₁ hd1_pos hd1).2 (hv2eq.symm.trans hpT_u)
    -- Walk forward from (pX + d₁) and (pT + d₂) along their periodic extensions until one hits X or T!
    -- Specifically, repF f pX c₁ (d₁ + t) and repF f pT c₂ (d₂ + t) both avoid specials for t = 0 .. min(c₁ - d₁, c₂ - d₂) - 1!
    -- Even simpler: prove by induction on t <= min (c₁ - d₁) (c₂ - d₂) that cfac f (pX + d₁ + t) k = cfac f (pT + d₂ + t) k!
    have hwalk_eq : ∀ t ≤ min (c₁ - d₁) (c₂ - d₂),
        cfac f (pX + d₁ + t) k = cfac f (pT + d₂ + t) k := by
      intro t
      induction t with
      | zero => intro _; simpa using hv2eq.symm
      | succ t ih =>
        intro ht
        have ih' := ih (by omega)
        have hns : cfac f (pX + d₁ + t) k ∉ specials n f k := by
          rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have h := havoid1 (d₁ + t) (by omega) (by omega)
          rwa [← Nat.add_assoc] at h
        have hnext := unique_right_ext hn0 hf hns rfl ih'.symm
        rw [cfac_eq_iff] at ih' ⊢
        intro r hr
        by_cases hr1 : r + 1 < k
        · have := ih' (r + 1) hr1
          have hA : pX + d₁ + (t + 1) + r = pX + d₁ + t + (r + 1) := by omega
          have hB : pT + d₂ + (t + 1) + r = pT + d₂ + t + (r + 1) := by omega
          rwa [hA, hB]
        · have hA : pX + d₁ + (t + 1) + r = pX + d₁ + t + k := by omega
          have hB : pT + d₂ + (t + 1) + r = pT + d₂ + t + k := by omega
          rw [hA, hB]; exact hnext
    rcases le_total (c₁ - d₁) (c₂ - d₂) with hle | hle
    · have hfin := hwalk_eq (c₁ - d₁) (by omega)
      have hA : pX + d₁ + (c₁ - d₁) = pX + c₁ := by omega
      rw [hA, hC1_ret] at hfin
      by_cases heq2 : c₁ - d₁ = c₂ - d₂
      · have hB : pT + d₂ + (c₁ - d₁) = pT + c₂ := by omega
        rw [hB, hC2_ret] at hfin
        exact hXT hfin
      · have := (havoid2 (d₂ + (c₁ - d₁)) (by omega) (by omega)).2
        rw [← Nat.add_assoc] at this
        exact this hfin.symm
    · have hfin := hwalk_eq (c₂ - d₂) (by omega)
      have hB : pT + d₂ + (c₂ - d₂) = pT + c₂ := by omega
      rw [hB, hC2_ret] at hfin
      by_cases heq2 : c₂ - d₂ = c₁ - d₁
      · have hA : pX + d₁ + (c₂ - d₂) = pX + c₁ := by omega
        rw [hA, hC1_ret] at hfin
        exact hXT hfin
      · have := (havoid1 (d₁ + (c₂ - d₂)) (by omega) (by omega)).2
        rw [← Nat.add_assoc] at this
        exact this hfin
  -- Next, follow the non-cycle outgoing edges (!aX from X, !aT from T) until first hitting C₁ ∪ C₂!
  have hex_exit : ∀ U (aU : Bool), U ∈ specials n f k →
      ∃ q, cfac f q k = U ∧ f (q + k) = !aU := by
    intro U aU hUsp
    have hmem : U ++ [!aU] ∈ facs n f (k + 1) := by
      have hfsp := (Finset.mem_filter.1 hUsp).2
      cases aU <;> [exact hfsp.2; exact hfsp.1]
    rcases (mem_facs_iff hn0 hf).1 hmem with ⟨q, hq⟩
    have hUlen : U.length = k := length_of_mem_facs (Finset.mem_filter.1 hUsp).1
    exact ⟨q, cfac_snoc_eq_append hUlen hq⟩
  obtain ⟨qX, hqX_u, hqX_a⟩ := hex_exit X aX hX_sp
  obtain ⟨qT, hqT_u, hqT_a⟩ := hex_exit T aT hT_sp
  -- First hit into C₁ ∪ C₂ from qX (length len₁) and from qT (length len₂)
  have hex_l1 : ∃ d, 0 < d ∧ cfac f (qX + d) k ∈ C₁ ∪ C₂ :=
    ⟨n, hn0, Finset.mem_union_left _ (by rw [cfac_periodic hf, hqX_u]; exact hX_C1)⟩
  set len₁ := Nat.find hex_l1
  have hlen1_pos : 0 < len₁ := (Nat.find_spec hex_l1).1
  have hlen1_mem : cfac f (qX + len₁) k ∈ C₁ ∪ C₂ := (Nat.find_spec hex_l1).2
  have hlen1_min : ∀ d, 0 < d → d < len₁ → cfac f (qX + d) k ∉ C₁ ∪ C₂ :=
    fun d hd1 hd2 hm => Nat.find_min hex_l1 hd2 ⟨hd1, hm⟩
  have hlen1_avoid : ∀ d, 0 < d → d < len₁ → cfac f (qX + d) k ∉ specials n f k := by
    intro d hd1 hd2 hsp
    apply hlen1_min d hd1 hd2
    rw [h2] at hsp; rcases Finset.mem_insert.1 hsp with h | h
    · exact Finset.mem_union_left _ (h ▸ hX_C1)
    · exact Finset.mem_union_right _ ((Finset.mem_singleton.1 h) ▸ hT_C2)
  have hex_l2 : ∃ d, 0 < d ∧ cfac f (qT + d) k ∈ C₁ ∪ C₂ :=
    ⟨n, hn0, Finset.mem_union_right _ (by rw [cfac_periodic hf, hqT_u]; exact hT_C2)⟩
  set len₂ := Nat.find hex_l2
  have hlen2_pos : 0 < len₂ := (Nat.find_spec hex_l2).1
  have hlen2_mem : cfac f (qT + len₂) k ∈ C₁ ∪ C₂ := (Nat.find_spec hex_l2).2
  have hlen2_min : ∀ d, 0 < d → d < len₂ → cfac f (qT + d) k ∉ C₁ ∪ C₂ :=
    fun d hd1 hd2 hm => Nat.find_min hex_l2 hd2 ⟨hd1, hm⟩
  have hlen2_avoid : ∀ d, 0 < d → d < len₂ → cfac f (qT + d) k ∉ specials n f k := by
    intro d hd1 hd2 hsp
    apply hlen2_min d hd1 hd2
    rw [h2] at hsp; rcases Finset.mem_insert.1 hsp with h | h
    · exact Finset.mem_union_left _ (h ▸ hX_C1)
    · exact Finset.mem_union_right _ ((Finset.mem_singleton.1 h) ▸ hT_C2)
  -- Helper: from any vertex in C₁ (at offset d < c₁), walking forward in ANY w with facs n w (k+1) = facs n f (k+1)
  -- follows C₁ deterministically to X (in (c₁ - d) % c₁ steps) without hitting T!
  -- Prove Z = cfac f (qX + len₁) k ∈ C₂ (it cannot be in C₁, else T is never reached from qX in f!)
  have hZ_C2 : cfac f (qX + len₁) k ∈ C₂ := by
    rcases Finset.mem_union.1 hlen1_mem with hC1 | hC2
    · exfalso
      -- If every path from X stays in C₁ ∪ {qX + 1 .. qX + len₁ - 1}, then T can never be reached from X!
      set R := C₁ ∪ (Finset.Ioo 0 len₁).image (fun d => cfac f (qX + d) k)
      have hT_notR : T ∉ R := by
        intro hmem
        rcases Finset.mem_union.1 hmem with h1' | h2'
        · exact Finset.disjoint_left.1 hC12_disj h1' hT_C2
        · rcases Finset.mem_image.1 h2' with ⟨d, hd, hdeq⟩
          rcases Finset.mem_Ioo.1 hd with ⟨hd1, hd2⟩
          exact hlen1_min d hd1 hd2 (Finset.mem_union_right _ (hdeq.symm ▸ hT_C2))
      -- Show R is closed under one step of f!
      have hclosed : ∀ i, cfac f i k ∈ R → cfac f (i + 1) k ∈ R := by
        intro i hi
        rcases Finset.mem_union.1 hi with h1' | h2'
        · rcases Finset.mem_image.1 h1' with ⟨d, hd, hdeq⟩
          simp only [Finset.mem_range] at hd
          by_cases hd0 : d = 0
          · subst hd0; simp only [Nat.add_zero] at hdeq
            have hiX : cfac f i k = X := hdeq.symm.trans hpX_u
            by_cases hfa : f (i + k) = aX
            · have hfw := forced_walk hn0 hf hf rfl (hiX.trans hpX_u.symm)
                (fun _ => hfa.trans hpX_a.symm) (fun t ht1 ht2 => by
                  rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact havoid1 t ht1 ht2)
              have h1step := hfw.1 1 hc1_pos
              rw [h1step]
              by_cases hc1eq : c₁ = 1
              · rw [← hc1eq, hC1_ret]; exact Finset.mem_union_left _ hX_C1
              · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨1, Finset.mem_range.2 (by omega), rfl⟩)
            · have hfb : f (i + k) = !aX := bool_eq_not_of_ne hfa
              have hfw := forced_walk hn0 hf hf rfl (hiX.trans hqX_u.symm)
                (fun _ => hfb.trans hqX_a.symm) hlen1_avoid
              have h1step := hfw.1 1 hlen1_pos
              rw [h1step]
              by_cases hl1eq : len₁ = 1
              · rw [← hl1eq]; exact Finset.mem_union_left _ hC1
              · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)
          · -- d > 0: not special, forced along C₁!
            have hns : cfac f (pX + d) k ∉ specials n f k := by
              rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact havoid1 d (by omega) hd
            have hnext := unique_right_ext hn0 hf hns hdeq.symm rfl
            have hstep : cfac f (i + 1) k = cfac f (pX + (d + 1)) k := by
              rw [cfac_eq_iff]
              intro r hr
              by_cases hr1 : r + 1 < k
              · have := (cfac_eq_iff.1 hdeq.symm) (r + 1) hr1
                have hA : i + 1 + r = i + (r + 1) := by omega
                have hB : pX + (d + 1) + r = pX + d + (r + 1) := by omega
                rwa [hA, hB]
              · have hA : i + 1 + r = i + k := by omega
                have hB : pX + (d + 1) + r = pX + d + k := by omega
                rw [hA, hB]; exact hnext
            rw [hstep]
            by_cases hlast : d + 1 = c₁
            · rw [hlast, hC1_ret]; exact Finset.mem_union_left _ hX_C1
            · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨d + 1, Finset.mem_range.2 (by omega), rfl⟩)
        · rcases Finset.mem_image.1 h2' with ⟨d, hd, hdeq⟩
          rcases Finset.mem_Ioo.1 hd with ⟨hd1, hd2⟩
          have hns := hlen1_avoid d hd1 hd2
          have hnext := unique_right_ext hn0 hf hns hdeq.symm rfl
          have hstep : cfac f (i + 1) k = cfac f (qX + (d + 1)) k := by
            rw [cfac_eq_iff]
            intro r hr
            by_cases hr1 : r + 1 < k
            · have := (cfac_eq_iff.1 hdeq.symm) (r + 1) hr1
              have hA : i + 1 + r = i + (r + 1) := by omega
              have hB : qX + (d + 1) + r = qX + d + (r + 1) := by omega
              rwa [hA, hB]
            · have hA : i + 1 + r = i + k := by omega
              have hB : qX + (d + 1) + r = qX + d + k := by omega
              rw [hA, hB]; exact hnext
          rw [hstep]
          by_cases hlast : d + 1 = len₁
          · rw [hlast]; exact Finset.mem_union_left _ hC1
          · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨d + 1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)
      -- By induction, cfac f (pX + t) k ∈ R for all t, contradicting that T occurs in f!
      have hallR : ∀ t, cfac f (pX + t) k ∈ R := by
        intro t
        induction t with
        | zero =>
          rw [Nat.add_zero, hpX_u]
          exact Finset.mem_union_left _ hX_C1
        | succ t ih => exact hclosed (pX + t) ih
      have hT_occ : ∃ t, cfac f (pX + t) k = T := by
        refine ⟨(pT + n - pX % n) % n, ?_⟩
        rw [← cfac_mod hn0 hf]
        have hp_lt : pX % n < n := Nat.mod_lt pX hn0
        have hmod : (pX + (pT + n - pX % n) % n) % n = pT % n := by
          have h1 : (pX % n + (pT + n - pX % n)) % n = pT % n := by
            have : pX % n + (pT + n - pX % n) = pT + n := by omega
            rw [this, Nat.add_mod_right]
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
          simpa [Nat.add_mod] using h1
        rw [hmod, cfac_mod hn0 hf, hpT_u]
      rcases hT_occ with ⟨t, ht⟩
      exact hT_notR (ht ▸ hallR t)
    · exact hC2
  -- Symmetrically, Y = cfac f (qT + len₂) k ∈ C₁!
  have hY_C1 : cfac f (qT + len₂) k ∈ C₁ := by
    rcases Finset.mem_union.1 hlen2_mem with hC1 | hC2
    · exact hC1
    · exfalso
      set R := C₂ ∪ (Finset.Ioo 0 len₂).image (fun d => cfac f (qT + d) k)
      have hX_notR : X ∉ R := by
        intro hmem
        rcases Finset.mem_union.1 hmem with h1' | h2'
        · exact Finset.disjoint_left.1 hC12_disj hX_C1 h1'
        · rcases Finset.mem_image.1 h2' with ⟨d, hd, hdeq⟩
          rcases Finset.mem_Ioo.1 hd with ⟨hd1, hd2⟩
          exact hlen2_min d hd1 hd2 (Finset.mem_union_left _ (hdeq.symm ▸ hX_C1))
      have hclosed : ∀ i, cfac f i k ∈ R → cfac f (i + 1) k ∈ R := by
        intro i hi
        rcases Finset.mem_union.1 hi with h1' | h2'
        · rcases Finset.mem_image.1 h1' with ⟨d, hd, hdeq⟩
          simp only [Finset.mem_range] at hd
          by_cases hd0 : d = 0
          · subst hd0; simp only [Nat.add_zero] at hdeq
            have hiT : cfac f i k = T := hdeq.symm.trans hpT_u
            by_cases hfa : f (i + k) = aT
            · have hfw := forced_walk hn0 hf hf rfl (hiT.trans hpT_u.symm)
                (fun _ => hfa.trans hpT_a.symm) (fun t ht1 ht2 => by
                  rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨(havoid2 t ht1 ht2).2, (havoid2 t ht1 ht2).1⟩)
              have h1step := hfw.1 1 hc2_pos
              rw [h1step]
              by_cases hc2eq : c₂ = 1
              · rw [← hc2eq, hC2_ret]; exact Finset.mem_union_left _ hT_C2
              · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨1, Finset.mem_range.2 (by omega), rfl⟩)
            · have hfb : f (i + k) = !aT := bool_eq_not_of_ne hfa
              have hfw := forced_walk hn0 hf hf rfl (hiT.trans hqT_u.symm)
                (fun _ => hfb.trans hqT_a.symm) hlen2_avoid
              have h1step := hfw.1 1 hlen2_pos
              rw [h1step]
              by_cases hl2eq : len₂ = 1
              · rw [← hl2eq]; exact Finset.mem_union_left _ hC2
              · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)
          · have hns : cfac f (pT + d) k ∉ specials n f k := by
              rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(havoid2 d (by omega) hd).2, (havoid2 d (by omega) hd).1⟩
            have hnext := unique_right_ext hn0 hf hns hdeq.symm rfl
            have hstep : cfac f (i + 1) k = cfac f (pT + (d + 1)) k := by
              rw [cfac_eq_iff]
              intro r hr
              by_cases hr1 : r + 1 < k
              · have := (cfac_eq_iff.1 hdeq.symm) (r + 1) hr1
                have hA : i + 1 + r = i + (r + 1) := by omega
                have hB : pT + (d + 1) + r = pT + d + (r + 1) := by omega
                rwa [hA, hB]
              · have hA : i + 1 + r = i + k := by omega
                have hB : pT + (d + 1) + r = pT + d + k := by omega
                rw [hA, hB]; exact hnext
            rw [hstep]
            by_cases hlast : d + 1 = c₂
            · rw [hlast, hC2_ret]; exact Finset.mem_union_left _ hT_C2
            · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨d + 1, Finset.mem_range.2 (by omega), rfl⟩)
        · rcases Finset.mem_image.1 h2' with ⟨d, hd, hdeq⟩
          rcases Finset.mem_Ioo.1 hd with ⟨hd1, hd2⟩
          have hns := hlen2_avoid d hd1 hd2
          have hnext := unique_right_ext hn0 hf hns hdeq.symm rfl
          have hstep : cfac f (i + 1) k = cfac f (qT + (d + 1)) k := by
            rw [cfac_eq_iff]
            intro r hr
            by_cases hr1 : r + 1 < k
            · have := (cfac_eq_iff.1 hdeq.symm) (r + 1) hr1
              have hA : i + 1 + r = i + (r + 1) := by omega
              have hB : qT + (d + 1) + r = qT + d + (r + 1) := by omega
              rwa [hA, hB]
            · have hA : i + 1 + r = i + k := by omega
              have hB : qT + (d + 1) + r = qT + d + k := by omega
              rw [hA, hB]; exact hnext
          rw [hstep]
          by_cases hlast : d + 1 = len₂
          · rw [hlast]; exact Finset.mem_union_left _ hC2
          · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨d + 1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)
      have hallR : ∀ t, cfac f (pT + t) k ∈ R := by
        intro t
        induction t with
        | zero =>
          rw [Nat.add_zero, hpT_u]
          exact Finset.mem_union_left _ hT_C2
        | succ t ih => exact hclosed (pT + t) ih
      have hX_occ : ∃ t, cfac f (pT + t) k = X := by
        refine ⟨(pX + n - pT % n) % n, ?_⟩
        rw [← cfac_mod hn0 hf]
        have hp_lt : pT % n < n := Nat.mod_lt pT hn0
        have hmod : (pT + (pX + n - pT % n) % n) % n = pX % n := by
          have h1 : (pT % n + (pX + n - pT % n)) % n = pX % n := by
            have : pT % n + (pX + n - pT % n) = pX + n := by omega
            rw [this, Nat.add_mod_right]
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
          simpa [Nat.add_mod] using h1
        rw [hmod, cfac_mod hn0 hf, hpX_u]
      rcases hX_occ with ⟨t, ht⟩
      exact hX_notR (ht ▸ hallR t)
  -- Extract the exact indices dZ < c₂ (where Z = cfac f (pT + dZ) k) and dY < c₁ (where Y = cfac f (pX + dY) k)
  rcases Finset.mem_image.1 hZ_C2 with ⟨dZ, hdZ_mem, hdZ_eq⟩
  rcases Finset.mem_image.1 hY_C1 with ⟨dY, hdY_mem, hdY_eq⟩
  simp only [Finset.mem_range] at hdZ_mem hdY_mem
  -- Define the two block-transition lengths from X to T (m₁ = len₁ + q₁) and from T to X (m₂ = len₂ + p₂)!
  set q₁ := if dZ = 0 then 0 else c₂ - dZ
  set p₂ := if dY = 0 then 0 else c₁ - dY
  set m₁ := len₁ + q₁
  set m₂ := len₂ + p₂
  -- Verify: from qX, walking m₁ steps reaches T without hitting {X, T} in the interior!
  have hm1_reach : cfac f (qX + m₁) k = T ∧ ∀ d, 0 < d → d < m₁ → cfac f (qX + d) k ∉ specials n f k := by
    by_cases hZ0 : dZ = 0
    · simp only [m₁, q₁, hZ0, ↓reduceIte, Nat.add_zero]
      have hZ_T : cfac f (qX + len₁) k = T := by rw [← hdZ_eq, hZ0, Nat.add_zero, hpT_u]
      exact ⟨hZ_T, hlen1_avoid⟩
    · simp only [m₁, q₁, hZ0, ↓reduceIte]
      have hfw := forced_walk hn0 hf hf rfl (p := pT + dZ) (j := qX + len₁) (h := c₂ - dZ) (hdZ_eq.symm)
        (fun _ => by
          have hns : cfac f (pT + dZ) k ∉ specials n f k := by
            rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(havoid2 dZ (by omega) hdZ_mem).2, (havoid2 dZ (by omega) hdZ_mem).1⟩
          exact unique_right_ext hn0 hf hns hdZ_eq.symm rfl)
        (fun t ht1 ht2 => by
          rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have h := havoid2 (dZ + t) (by omega) (by omega)
          rw [← Nat.add_assoc] at h; exact ⟨h.2, h.1⟩)
      have hfin := hfw.1 (c₂ - dZ) le_rfl
      have hA : qX + (len₁ + (c₂ - dZ)) = qX + len₁ + (c₂ - dZ) := by omega
      have hB : pT + dZ + (c₂ - dZ) = pT + c₂ := by omega
      rw [hA, hfin, hB, hC2_ret]
      refine ⟨rfl, ?_⟩
      intro d hd1 hd2
      by_cases hdl : d < len₁
      · exact hlen1_avoid d hd1 hdl
      · have heq := hfw.1 (d - len₁) (by omega)
        have hC : qX + d = qX + len₁ + (d - len₁) := by omega
        rw [hC, heq]
        rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have h := havoid2 (dZ + (d - len₁)) (by omega) (by omega)
        rw [← Nat.add_assoc] at h; exact ⟨h.2, h.1⟩
  have hm2_reach : cfac f (qT + m₂) k = X ∧ ∀ d, 0 < d → d < m₂ → cfac f (qT + d) k ∉ specials n f k := by
    by_cases hY0 : dY = 0
    · simp only [m₂, p₂, hY0, ↓reduceIte, Nat.add_zero]
      have hY_X : cfac f (qT + len₂) k = X := by rw [← hdY_eq, hY0, Nat.add_zero, hpX_u]
      exact ⟨hY_X, hlen2_avoid⟩
    · simp only [m₂, p₂, hY0, ↓reduceIte]
      have hfw := forced_walk hn0 hf hf rfl (p := pX + dY) (j := qT + len₂) (h := c₁ - dY) (hdY_eq.symm)
        (fun _ => by
          have hns : cfac f (pX + dY) k ∉ specials n f k := by
            rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact havoid1 dY (by omega) hdY_mem
          exact unique_right_ext hn0 hf hns hdY_eq.symm rfl)
        (fun t ht1 ht2 => by
          rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have h := havoid1 (dY + t) (by omega) (by omega)
          rw [← Nat.add_assoc] at h; exact h)
      have hfin := hfw.1 (c₁ - dY) le_rfl
      have hA : qT + (len₂ + (c₁ - dY)) = qT + len₂ + (c₁ - dY) := by omega
      have hB : pX + dY + (c₁ - dY) = pX + c₁ := by omega
      rw [hA, hfin, hB, hC1_ret]
      refine ⟨rfl, ?_⟩
      intro d hd1 hd2
      by_cases hdl : d < len₂
      · exact hlen2_avoid d hd1 hdl
      · have heq := hfw.1 (d - len₂) (by omega)
        have hC : qT + d = qT + len₂ + (d - len₂) := by omega
        rw [hC, heq]
        rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have h := havoid1 (dY + (d - len₂)) (by omega) (by omega)
        rw [← Nat.add_assoc] at h; exact h
  have hov1 : k ≤ len₁ + c₁ + c₂ - Nat.gcd c₁ c₂ :=
    disjoint_cycles_overlap hc1_pos hc2_pos hdZ_mem hper1 hper2
      (hqX_u.trans hpX_u.symm) hdZ_eq.symm (fun t heq =>
        Finset.disjoint_left.1 hC12_disj
          (Finset.mem_image.2 ⟨t % c₁, Finset.mem_range.2 (Nat.mod_lt t hc1_pos), rfl⟩)
          (heq ▸ Finset.mem_image.2 ⟨dZ, Finset.mem_range.2 hdZ_mem, rfl⟩))
  have hov2 : k ≤ len₂ + c₁ + c₂ - Nat.gcd c₁ c₂ := by
    rw [Nat.add_assoc, Nat.add_comm c₁ c₂, ← Nat.add_assoc, Nat.gcd_comm c₁ c₂]
    exact disjoint_cycles_overlap hc2_pos hc1_pos hdY_mem hper2 hper1
      (hqT_u.trans hpT_u.symm) hdY_eq.symm (fun t heq =>
        Finset.disjoint_left.1 hC12_disj
          (heq ▸ Finset.mem_image.2 ⟨dY, Finset.mem_range.2 hdY_mem, rfl⟩)
          (Finset.mem_image.2 ⟨t % c₂, Finset.mem_range.2 (Nat.mod_lt t hc2_pos), rfl⟩))
  -- Now for ANY w ∈ {f, g} (periodic of period n with facs n w (k+1) = facs n f (k+1)),
  -- decompose ONE TURN of w starting at the X reached by M₂:
  -- Show there exist j₀, a >= 1, b >= 1 such that:
  --   a * c₁ + b * c₂ + m₁ + m₂ = n, AND
  --   cfac w (j₀ + k) n = U₁^a ++ M₁ ++ U₂^b ++ M₂ (where U₁, M₁, U₂, M₂ depend ONLY on f)!
  have hdecomp_w : ∀ w : ℕ → Bool, (∀ t, w (t + n) = w t) → facs n w (k + 1) = facs n f (k + 1) →
      ∃ j₀ a b, 1 ≤ a ∧ 1 ≤ b ∧ a * c₁ + b * c₂ + m₁ + m₂ = n ∧
        (∀ r < a, ∀ d < c₁, w (j₀ + k + r * c₁ + d) = f (pX + k + d)) ∧
        (∀ d < m₁, w (j₀ + k + a * c₁ + d) = f (qX + k + d)) ∧
        (∀ r < b, ∀ d < c₂, w (j₀ + k + a * c₁ + m₁ + r * c₂ + d) = f (pT + k + d)) ∧
        (∀ d < m₂, w (j₀ + k + a * c₁ + m₁ + b * c₂ + d) = f (qT + k + d)) := by
    intro w hw hfw
    have hX_len : X.length = k := length_of_mem_facs (Finset.mem_filter.1 hX_sp).1
    have hT_len : T.length = k := length_of_mem_facs (Finset.mem_filter.1 hT_sp).1
    -- The 4 deterministic block-transitions in w:
    have htr_X_cyc : ∀ j, cfac w j k = X → w (j + k) = aX →
        cfac w (j + c₁) k = X ∧
        (∀ d, 0 < d → d < c₁ → cfac w (j + d) k ∉ specials n f k) ∧
        (∀ d < c₁, w (j + k + d) = f (pX + k + d)) := by
      intro j hj hja
      have hwalk := forced_walk hn0 hf hw hfw (hj.trans hpX_u.symm)
        (fun _ => hja.trans hpX_a.symm)
        (fun d hd1 hd2 => by rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact havoid1 d hd1 hd2)
      refine ⟨(hwalk.1 c₁ le_rfl).trans hC1_ret, ?_, hwalk.2⟩
      intro d hd1 hd2 hsp
      rw [hwalk.1 d (by omega), h2] at hsp
      rcases Finset.mem_insert.1 hsp with h | h
      · exact (havoid1 d hd1 hd2).1 h
      · exact (havoid1 d hd1 hd2).2 (Finset.mem_singleton.1 h)
    have htr_X_go : ∀ j, cfac w j k = X → w (j + k) = !aX →
        cfac w (j + m₁) k = T ∧
        (∀ d, 0 < d → d < m₁ → cfac w (j + d) k ∉ specials n f k) ∧
        (∀ d < m₁, w (j + k + d) = f (qX + k + d)) := by
      intro j hj hja
      have hwalk := forced_walk hn0 hf hw hfw (hj.trans hqX_u.symm)
        (fun _ => hja.trans hqX_a.symm) hm1_reach.2
      refine ⟨(hwalk.1 m₁ le_rfl).trans hm1_reach.1, ?_, hwalk.2⟩
      intro d hd1 hd2 hsp
      rw [hwalk.1 d (by omega)] at hsp
      exact hm1_reach.2 d hd1 hd2 hsp
    have htr_T_cyc : ∀ j, cfac w j k = T → w (j + k) = aT →
        cfac w (j + c₂) k = T ∧
        (∀ d, 0 < d → d < c₂ → cfac w (j + d) k ∉ specials n f k) ∧
        (∀ d < c₂, w (j + k + d) = f (pT + k + d)) := by
      intro j hj hja
      have hwalk := forced_walk hn0 hf hw hfw (hj.trans hpT_u.symm)
        (fun _ => hja.trans hpT_a.symm)
        (fun d hd1 hd2 => by
          rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(havoid2 d hd1 hd2).2, (havoid2 d hd1 hd2).1⟩)
      refine ⟨(hwalk.1 c₂ le_rfl).trans hC2_ret, ?_, hwalk.2⟩
      intro d hd1 hd2 hsp
      rw [hwalk.1 d (by omega), h2] at hsp
      rcases Finset.mem_insert.1 hsp with h | h
      · exact (havoid2 d hd1 hd2).2 h
      · exact (havoid2 d hd1 hd2).1 (Finset.mem_singleton.1 h)
    have htr_T_go : ∀ j, cfac w j k = T → w (j + k) = !aT →
        cfac w (j + m₂) k = X ∧
        (∀ d, 0 < d → d < m₂ → cfac w (j + d) k ∉ specials n f k) ∧
        (∀ d < m₂, w (j + k + d) = f (qT + k + d)) := by
      intro j hj hja
      have hwalk := forced_walk hn0 hf hw hfw (hj.trans hqT_u.symm)
        (fun _ => hja.trans hqT_a.symm) hm2_reach.2
      refine ⟨(hwalk.1 m₂ le_rfl).trans hm2_reach.1, ?_, hwalk.2⟩
      intro d hd1 hd2 hsp
      rw [hwalk.1 d (by omega)] at hsp
      exact hm2_reach.2 d hd1 hd2 hsp
    -- Helper: find occurrences of each of the 4 transitions in w!
    have hex_w : ∀ U b, U ∈ specials n f k → ∃ j, cfac w j k = U ∧ w (j + k) = b := by
      intro U b hUsp
      have hmem : U ++ [b] ∈ facs n w (k + 1) := by
        rw [hfw]; have hfsp := (Finset.mem_filter.1 hUsp).2
        cases b <;> [exact hfsp.1; exact hfsp.2]
      rcases (mem_facs_iff hn0 hw).1 hmem with ⟨j, hj⟩
      have hUlen : U.length = k := length_of_mem_facs (Finset.mem_filter.1 hUsp).1
      exact ⟨j, cfac_snoc_eq_append hUlen hj⟩
    -- Pick an occurrence jT0 of T taking !aT, and let j₀ = jT0 + m₂ (which is an occurrence of X)!
    obtain ⟨jT0, hjT0_u, hjT0_a⟩ := hex_w T (!aT) hT_sp
    obtain ⟨hj0_u, _, _⟩ := htr_T_go jT0 hjT0_u hjT0_a
    set j₀ := jT0 + m₂
    -- Starting at j₀ (an occurrence of X), count how many X-cycles a occur before the FIRST X-exit (taking !aX)!
    -- Claim: there exists a >= 0 such that j₀ + a * c₁ < j₀ + n, cfac w (j₀ + r * c₁) k = X and w (j₀ + r * c₁ + k) = aX for r < a,
    -- and cfac w (j₀ + a * c₁) k = X and w (j₀ + a * c₁ + k) = !aX!
    have hex_Xexit : ∃ a, a * c₁ < n ∧
        (∀ r < a, cfac w (j₀ + r * c₁) k = X ∧ w (j₀ + r * c₁ + k) = aX) ∧
        cfac w (j₀ + a * c₁) k = X ∧ w (j₀ + a * c₁ + k) = !aX := by
      -- Otherwise every step stays in X-cycle forever, so T never occurs in w!
      have hex_ne : ∃ r, cfac w (j₀ + r * c₁) k = X ∧ w (j₀ + r * c₁ + k) = !aX := by
        by_contra hno
        push Not at hno
        have hall : ∀ r, cfac w (j₀ + r * c₁) k = X ∧ w (j₀ + r * c₁ + k) = aX ∧
            ∀ d, 0 < d → d < c₁ → cfac w (j₀ + r * c₁ + d) k ∉ specials n f k := by
          intro r
          induction r with
          | zero =>
            have h0 : w (j₀ + k) = aX := by
              have hne := hno 0 (by simpa using hj0_u)
              simpa using bool_eq_of_ne_not hne
            exact ⟨by simpa using hj0_u, by simpa using h0, fun d hd1 hd2 => by
              simpa using (htr_X_cyc j₀ hj0_u h0).2.1 d hd1 hd2⟩
          | succ r ih =>
            have hret := (htr_X_cyc (j₀ + r * c₁) ih.1 ih.2.1).1
            have hidx : j₀ + r * c₁ + c₁ = j₀ + (r + 1) * c₁ := by ring
            rw [hidx] at hret
            have ha' : w (j₀ + (r + 1) * c₁ + k) = aX :=
              bool_eq_of_ne_not (hno (r + 1) hret)
            exact ⟨hret, ha', (htr_X_cyc _ hret ha').2.1⟩
        -- Then cfac w (j₀ + t) k ≠ T for ALL t!
        have hnoT : ∀ t, cfac w (j₀ + t) k ≠ T := by
          intro t
          set r := t / c₁; set d := t % c₁
          have hdiv : r * c₁ + d = t := div_mod_eq
          have ht_eq : j₀ + t = j₀ + r * c₁ + d := by omega
          rw [ht_eq]
          by_cases hd0 : d = 0
          · rw [hd0, Nat.add_zero, (hall r).1]; exact hXT
          · intro hEq; exact (hall r).2.2 d (by omega) (Nat.mod_lt t hc1_pos) (hEq.symm ▸ hT_sp)
        exact hnoT ((jT0 + n - j₀ % n) % n) (by
          rw [← cfac_mod hn0 hw]
          have hjlt : j₀ % n < n := Nat.mod_lt j₀ hn0
          have hmod : (j₀ + (jT0 + n - j₀ % n) % n) % n = jT0 % n := by
            have h1 : (j₀ % n + (jT0 + n - j₀ % n)) % n = jT0 % n := by
              have : j₀ % n + (jT0 + n - j₀ % n) = jT0 + n := by omega
              rw [this, Nat.add_mod_right]
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
            simpa [Nat.add_mod] using h1
          rw [hmod, cfac_mod hn0 hw, hjT0_u])
      have hex_ne' : ∃ r, w (j₀ + r * c₁ + k) ≠ aX := by
        rcases hex_ne with ⟨r, _, hr⟩
        exact ⟨r, by rw [hr]; exact Bool.not_ne_self aX⟩
      set a := Nat.find hex_ne'
      have ha_ne : w (j₀ + a * c₁ + k) ≠ aX := Nat.find_spec hex_ne'
      have ha_prev : ∀ r ≤ a, cfac w (j₀ + r * c₁) k = X ∧ (r < a → w (j₀ + r * c₁ + k) = aX) := by
        intro r
        induction r with
        | zero =>
          intro hr
          refine ⟨by simpa using hj0_u, fun h0 => ?_⟩
          by_contra hne; exact Nat.find_min hex_ne' h0 hne
        | succ r ih =>
          intro hr
          have ih' := ih (by omega)
          have hret := (htr_X_cyc (j₀ + r * c₁) ih'.1 (ih'.2 (by omega))).1
          have hidx : j₀ + r * c₁ + c₁ = j₀ + (r + 1) * c₁ := by ring
          rw [hidx] at hret
          refine ⟨hret, fun hlt => ?_⟩
          by_contra hne; exact Nat.find_min hex_ne' hlt hne
      have ha_lt : a * c₁ < n := by
        by_contra hge; push Not at hge
        have hnoT : ∀ t < n, cfac w (j₀ + t) k ≠ T := by
          intro t ht
          set r := t / c₁; set d := t % c₁
          have hdiv : r * c₁ + d = t := div_mod_eq
          have hr_lt : r < a := div_lt_of_lt_mul' (by omega)
          have ht_eq : j₀ + t = j₀ + r * c₁ + d := by omega
          rw [ht_eq]
          by_cases hd0 : d = 0
          · rw [hd0, Nat.add_zero, (ha_prev r (by omega)).1]; exact hXT
          · intro hEq
            exact (htr_X_cyc _ (ha_prev r (by omega)).1 ((ha_prev r (by omega)).2 hr_lt)).2.1
              d (by omega) (Nat.mod_lt t hc1_pos) (hEq.symm ▸ hT_sp)
        exact hnoT ((jT0 + n - j₀ % n) % n) (Nat.mod_lt _ hn0) (by
          rw [← cfac_mod hn0 hw]
          have hjlt : j₀ % n < n := Nat.mod_lt j₀ hn0
          have hmod : (j₀ + (jT0 + n - j₀ % n) % n) % n = jT0 % n := by
            have h1 : (j₀ % n + (jT0 + n - j₀ % n)) % n = jT0 % n := by
              have : j₀ % n + (jT0 + n - j₀ % n) = jT0 + n := by omega
              rw [this, Nat.add_mod_right]
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
            simpa [Nat.add_mod] using h1
          rw [hmod, cfac_mod hn0 hw, hjT0_u])
      refine ⟨a, ha_lt, fun r hr => ⟨(ha_prev r (by omega)).1, (ha_prev r (by omega)).2 hr⟩,
        (ha_prev a le_rfl).1, bool_eq_not_of_ne ha_ne⟩
    rcases hex_Xexit with ⟨a, ha_lt, ha_prev, hjX_u, hjX_exit⟩
    set jT1 := j₀ + a * c₁ + m₁
    obtain ⟨hjT1_u, hjT1_avoid, hjT1_walk⟩ := htr_X_go (j₀ + a * c₁) hjX_u hjX_exit
    -- Similarly from jT1 (an occurrence of T), follow T-cycles b times until the FIRST T-exit (taking !aT)!
    have hex_Texit : ∃ b, b * c₂ < n ∧
        (∀ r < b, cfac w (jT1 + r * c₂) k = T ∧ w (jT1 + r * c₂ + k) = aT) ∧
        cfac w (jT1 + b * c₂) k = T ∧ w (jT1 + b * c₂ + k) = !aT := by
      have hex_ne : ∃ r, w (jT1 + r * c₂ + k) ≠ aT := by
        by_contra hno; push Not at hno
        have hall : ∀ r, cfac w (jT1 + r * c₂) k = T ∧
            ∀ d, 0 < d → d < c₂ → cfac w (jT1 + r * c₂ + d) k ∉ specials n f k := by
          intro r
          induction r with
          | zero =>
            exact ⟨by simpa using hjT1_u, fun d hd1 hd2 => by
              simpa using (htr_T_cyc jT1 hjT1_u (by simpa using hno 0)).2.1 d hd1 hd2⟩
          | succ r ih =>
            have hret := (htr_T_cyc (jT1 + r * c₂) ih.1 (hno r)).1
            have hidx : jT1 + r * c₂ + c₂ = jT1 + (r + 1) * c₂ := by ring
            rw [hidx] at hret
            exact ⟨hret, (htr_T_cyc _ hret (hno (r + 1))).2.1⟩
        have hnoX : ∀ t, cfac w (jT1 + t) k ≠ X := by
          intro t
          set r := t / c₂; set d := t % c₂
          have hdiv : r * c₂ + d = t := div_mod_eq
          have ht_eq : jT1 + t = jT1 + r * c₂ + d := by omega
          rw [ht_eq]
          by_cases hd0 : d = 0
          · rw [hd0, Nat.add_zero, (hall r).1]; exact hXT.symm
          · intro hEq; exact (hall r).2 d (by omega) (Nat.mod_lt t hc2_pos) (hEq.symm ▸ hX_sp)
        exact hnoX ((j₀ + n - jT1 % n) % n) (by
          rw [← cfac_mod hn0 hw]
          have hjlt : jT1 % n < n := Nat.mod_lt jT1 hn0
          have hmod : (jT1 + (j₀ + n - jT1 % n) % n) % n = j₀ % n := by
            have h1 : (jT1 % n + (j₀ + n - jT1 % n)) % n = j₀ % n := by
              have : jT1 % n + (j₀ + n - jT1 % n) = j₀ + n := by omega
              rw [this, Nat.add_mod_right]
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
            simpa [Nat.add_mod] using h1
          rw [hmod, cfac_mod hn0 hw, hj0_u])
      set b := Nat.find hex_ne
      have hb_ne : w (jT1 + b * c₂ + k) ≠ aT := Nat.find_spec hex_ne
      have hb_prev : ∀ r ≤ b, cfac w (jT1 + r * c₂) k = T ∧ (r < b → w (jT1 + r * c₂ + k) = aT) := by
        intro r
        induction r with
        | zero =>
          intro hr
          refine ⟨by simpa using hjT1_u, fun h0 => ?_⟩
          by_contra hne; exact Nat.find_min hex_ne h0 hne
        | succ r ih =>
          intro hr
          have ih' := ih (by omega)
          have hret := (htr_T_cyc (jT1 + r * c₂) ih'.1 (ih'.2 (by omega))).1
          have hidx : jT1 + r * c₂ + c₂ = jT1 + (r + 1) * c₂ := by ring
          rw [hidx] at hret
          refine ⟨hret, fun hlt => ?_⟩
          by_contra hne; exact Nat.find_min hex_ne hlt hne
      have hb_lt : b * c₂ < n := by
        by_contra hge; push Not at hge
        have hnoX : ∀ t < n, cfac w (jT1 + t) k ≠ X := by
          intro t ht
          set r := t / c₂; set d := t % c₂
          have hdiv : r * c₂ + d = t := div_mod_eq
          have hr_lt : r < b := div_lt_of_lt_mul' (by omega)
          have ht_eq : jT1 + t = jT1 + r * c₂ + d := by omega
          rw [ht_eq]
          by_cases hd0 : d = 0
          · rw [hd0, Nat.add_zero, (hb_prev r (by omega)).1]; exact hXT.symm
          · intro hEq
            exact (htr_T_cyc _ (hb_prev r (by omega)).1 ((hb_prev r (by omega)).2 hr_lt)).2.1
              d (by omega) (Nat.mod_lt t hc2_pos) (hEq.symm ▸ hX_sp)
        exact hnoX ((j₀ + n - jT1 % n) % n) (Nat.mod_lt _ hn0) (by
          rw [← cfac_mod hn0 hw]
          have hjlt : jT1 % n < n := Nat.mod_lt jT1 hn0
          have hmod : (jT1 + (j₀ + n - jT1 % n) % n) % n = j₀ % n := by
            have h1 : (jT1 % n + (j₀ + n - jT1 % n)) % n = j₀ % n := by
              have : jT1 % n + (j₀ + n - jT1 % n) = j₀ + n := by omega
              rw [this, Nat.add_mod_right]
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
            simpa [Nat.add_mod] using h1
          rw [hmod, cfac_mod hn0 hw, hj0_u])
      refine ⟨b, hb_lt, fun r hr => ⟨(hb_prev r (by omega)).1, (hb_prev r (by omega)).2 hr⟩,
        (hb_prev b le_rfl).1, bool_eq_not_of_ne hb_ne⟩
    rcases hex_Texit with ⟨b, hb_lt, hb_prev, hjT_u, hjT_exit⟩
    obtain ⟨hj1_u, hj1_avoid, hj1_walk⟩ := htr_T_go (jT1 + b * c₂) hjT_u hjT_exit
    set j₁ := jT1 + b * c₂ + m₂
    -- Notice j₁ = j₀ + (a * c₁ + m₁ + b * c₂ + m₂).
    -- Claim 1: j₁ <= j₀ + n! (Because jT0 + m₂ = j₀, so jT0 + n is an occurrence of T taking !aT in [j₀, j₀ + n),
    -- and our FIRST T-exit after j₀ is at jT1 + b * c₂ <= jT0 + n!)
    have hfirst_Texit_le : jT1 + b * c₂ ≤ jT0 + n := by
      -- jT0 + n >= j₀? Check: could m₂ > n? No! In fact let's check: does jT0 + n > j₀?
      -- Even better: jT0 + n is a T-exit, and between j₀ and jT1 + b * c₂ there is NO T-exit!
      -- Wait: what if m₂ > n? Can m₂ >= n? No, because from jT0, cfac w (jT0 + d) k ∉ {X, T} for 0 < d < m₂,
      -- while cfac w (jT0 + n) k = T ∈ {X, T}, so m₂ < n!!
      have hm2_lt_n : m₂ < n := by
        by_contra hge; push Not at hge
        by_cases hmeq : m₂ = n
        · have h1 := (htr_T_go jT0 hjT0_u hjT0_a).1
          rw [hmeq, cfac_periodic hw, hjT0_u] at h1
          exact hXT h1.symm
        · exact (htr_T_go jT0 hjT0_u hjT0_a).2.1 n hn0 (by omega)
            (by rw [cfac_periodic hw, hjT0_u]; exact hT_sp)
      -- Now j₀ = jT0 + m₂ < jT0 + n, and cfac w (jT0 + n) k = T with w (jT0 + n + k) = !aT!
      by_contra hgt; push Not at hgt
      -- Then jT0 + n lies strictly between j₀ and jT1 + b * c₂!
      -- Check all 3 intervals [j₀, j₀ + a*c₁), [j₀ + a*c₁, jT1), [jT1, jT1 + b*c₂): NONE contains a T-exit!
      by_cases hA : jT0 + n < j₀ + a * c₁
      · set t := jT0 + n - j₀
        set r := t / c₁; set d := t % c₁
        have hdiv : r * c₁ + d = t := div_mod_eq
        have hr_lt : r < a := div_lt_of_lt_mul' (by omega)
        have ht_eq : jT0 + n = j₀ + r * c₁ + d := by omega
        by_cases hd0 : d = 0
        · have h1 : cfac w (jT0 + n) k = X := by rw [ht_eq, hd0, Nat.add_zero]; exact (ha_prev r hr_lt).1
          rw [cfac_periodic hw, hjT0_u] at h1; exact hXT h1.symm
        · exact (htr_X_cyc _ (ha_prev r hr_lt).1 (ha_prev r hr_lt).2).2.1 d (by omega) (Nat.mod_lt t hc1_pos)
            (by rw [← ht_eq, cfac_periodic hw, hjT0_u]; exact hT_sp)
      · by_cases hB : jT0 + n < jT1
        · by_cases heqX : jT0 + n = j₀ + a * c₁
          · have h1 := hjX_u; rw [← heqX, cfac_periodic hw, hjT0_u] at h1; exact hXT h1.symm
          · exact hjT1_avoid (jT0 + n - (j₀ + a * c₁)) (by omega) (by omega)
              (by rw [show j₀ + a * c₁ + (jT0 + n - (j₀ + a * c₁)) = jT0 + n by omega, cfac_periodic hw, hjT0_u]; exact hT_sp)
        · set t := jT0 + n - jT1
          set r := t / c₂; set d := t % c₂
          have hdiv : r * c₂ + d = t := div_mod_eq
          have hr_lt : r < b := div_lt_of_lt_mul' (by omega)
          have ht_eq : jT0 + n = jT1 + r * c₂ + d := by omega
          by_cases hd0 : d = 0
          · have h1 : w (jT0 + n + k) = aT := by rw [ht_eq, hd0, Nat.add_zero]; exact (hb_prev r hr_lt).2
            rw [show jT0 + n + k = (jT0 + k) + n by omega, hw, hjT0_a] at h1
            exact Bool.not_ne_self aT h1
          · exact (htr_T_cyc _ (hb_prev r hr_lt).1 (hb_prev r hr_lt).2).2.1 d (by omega) (Nat.mod_lt t hc2_pos)
              (by rw [← ht_eq, cfac_periodic hw, hjT0_u]; exact hT_sp)
    have hj1_le : j₁ ≤ j₀ + n := by omega
    -- Claim 2: j₁ = j₀ + n! (If j₁ < j₀ + n, then there are >= 2 visits to X and >= 2 visits to T in one turn,
    -- which gives an interlaced X, T, X, T with distinct right extensions!)
    -- First show: we have a >= 1 and b >= 1 if j₁ = j₀ + n!
    -- Even better: prove j₁ = j₀ + n directly using interlaced_occurrences!
    have hj1_eq : j₁ = j₀ + n := by
      by_contra hlt
      have hj1_lt : j₁ < j₀ + n := by omega
      -- We have:
      --   Visit 1 to X: ends with X-exit at x₁ := j₀ + a * c₁ (taking !aX)
      --   Visit 1 to T: ends with T-exit at t₁ := jT1 + b * c₂ (taking !aT), with x₁ < t₁ < j₁
      --   Visit 2 starts at j₁ (which is an X) and ends at jT0 + n (which is a T-exit, with j₁ < jT0 + n < j₀ + n? No, jT0 + n = j₀ + n - m₂!)
      -- Actually: between j₁ (an X) and jT0 + n (a T-exit), there MUST be an X-exit x₂ in [j₁, jT0 + n)
      -- (because j₁ is an X and jT0 + n is a T, so the path cannot stay in X-cycles forever!).
      -- Wait: let's also find an occurrence of X taking aX (say xA in [j₀, j₀ + n)) and an occurrence of T taking aT (say tA in [j₀, j₀ + n))!
      obtain ⟨xA₀, hxA0_u, hxA0_a⟩ := hex_w X aX hX_sp
      obtain ⟨tA₀, htA0_u, htA0_a⟩ := hex_w T aT hT_sp
      let toRange := fun x => j₀ + (x + n - j₀ % n) % n
      have hto_mod : ∀ x, toRange x % n = x % n := by
        intro x; simp only [toRange]
        have hjlt : j₀ % n < n := Nat.mod_lt j₀ hn0
        have h1 : (j₀ % n + (x + n - j₀ % n)) % n = x % n := by
          have : j₀ % n + (x + n - j₀ % n) = x + n := by omega
          rw [this, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        simpa [Nat.add_mod] using h1
      set xA := toRange xA₀
      set tA := toRange tA₀
      have hxA_in : j₀ ≤ xA ∧ xA < j₀ + n :=
        ⟨Nat.le_add_right _ _, by dsimp only [xA, toRange]; have := Nat.mod_lt (xA₀ + n - j₀ % n) hn0; omega⟩
      have htA_in : j₀ ≤ tA ∧ tA < j₀ + n :=
        ⟨Nat.le_add_right _ _, by dsimp only [tA, toRange]; have := Nat.mod_lt (tA₀ + n - j₀ % n) hn0; omega⟩
      have hxA_u : cfac w xA k = X := by rw [← cfac_mod hn0 hw, hto_mod, cfac_mod hn0 hw, hxA0_u]
      have hxA_a : w (xA + k) = aX := by
        have : w (xA + k) = w (xA₀ + k) := periodic_of_mod_eq hn0 hw (by rw [Nat.add_mod, hto_mod, ← Nat.add_mod])
        rw [this, hxA0_a]
      have htA_u : cfac w tA k = T := by rw [← cfac_mod hn0 hw, hto_mod, cfac_mod hn0 hw, htA0_u]
      have htA_a : w (tA + k) = aT := by
        have : w (tA + k) = w (tA₀ + k) := periodic_of_mod_eq hn0 hw (by rw [Nat.add_mod, hto_mod, ← Nat.add_mod])
        rw [this, htA0_a]
      have hj1_lt_T0 : j₁ < jT0 + n := by
        by_contra hge; push Not at hge
        by_cases heq1 : j₁ = jT0 + n
        · rw [heq1, cfac_periodic hw, hjT0_u] at hj1_u; exact hXT hj1_u.symm
        · by_cases heq2 : jT0 + n = jT1 + b * c₂
          · omega
          · exact hj1_avoid (jT0 + n - (jT1 + b * c₂)) (by omega) (by omega)
              (by rw [show jT1 + b * c₂ + (jT0 + n - (jT1 + b * c₂)) = jT0 + n by omega,
                      cfac_periodic hw, hjT0_u]; exact hT_sp)
      -- Find an X-exit x₂ in [j₁, jT0 + n)!
      have hex_x2 : ∃ x₂, j₁ ≤ x₂ ∧ x₂ < jT0 + n ∧ cfac w x₂ k = X ∧ w (x₂ + k) = !aX ∧
          (∀ t, j₁ ≤ t → t < x₂ → cfac w t k ≠ T) := by
        -- Start at j₁ (which is X), take X-cycles until first !aX; it must happen before jT0 + n (which is T)!
        have hex_ne : ∃ r, w (j₁ + r * c₁ + k) ≠ aX := by
          by_contra hno; push Not at hno
          have hall : ∀ r, cfac w (j₁ + r * c₁) k = X ∧
              ∀ d, 0 < d → d < c₁ → cfac w (j₁ + r * c₁ + d) k ∉ specials n f k := by
            intro r
            induction r with
            | zero => exact ⟨by simpa using hj1_u, fun d hd1 hd2 => by
                simpa using (htr_X_cyc j₁ hj1_u (by simpa using hno 0)).2.1 d hd1 hd2⟩
            | succ r ih =>
              have hret := (htr_X_cyc (j₁ + r * c₁) ih.1 (hno r)).1
              have hidx : j₁ + r * c₁ + c₁ = j₁ + (r + 1) * c₁ := by ring
              rw [hidx] at hret
              exact ⟨hret, (htr_X_cyc _ hret (hno (r + 1))).2.1⟩
          set t := jT0 + n - j₁
          set r := t / c₁; set d := t % c₁
          have hdiv : r * c₁ + d = t := div_mod_eq
          have ht_eq : jT0 + n = j₁ + r * c₁ + d := by omega
          by_cases hd0 : d = 0
          · have h1 : cfac w (jT0 + n) k = X := by rw [ht_eq, hd0, Nat.add_zero]; exact (hall r).1
            rw [cfac_periodic hw, hjT0_u] at h1; exact hXT h1.symm
          · exact (hall r).2 d (by omega) (Nat.mod_lt t hc1_pos)
              (by rw [← ht_eq, cfac_periodic hw, hjT0_u]; exact hT_sp)
        set r₀ := Nat.find hex_ne
        have hr0_ne : w (j₁ + r₀ * c₁ + k) ≠ aX := Nat.find_spec hex_ne
        have hr0_prev : ∀ r ≤ r₀, cfac w (j₁ + r * c₁) k = X ∧ (r < r₀ → w (j₁ + r * c₁ + k) = aX) := by
          intro r
          induction r with
          | zero => intro _; exact ⟨by simpa using hj1_u, fun h0 => by by_contra hne; exact Nat.find_min hex_ne h0 hne⟩
          | succ r ih =>
            intro hr; have ih' := ih (by omega)
            have hret := (htr_X_cyc (j₁ + r * c₁) ih'.1 (ih'.2 (by omega))).1
            have hidx : j₁ + r * c₁ + c₁ = j₁ + (r + 1) * c₁ := by ring
            rw [hidx] at hret
            exact ⟨hret, fun hlt => by by_contra hne; exact Nat.find_min hex_ne hlt hne⟩
        have hlt_T0 : j₁ + r₀ * c₁ < jT0 + n := by
          by_contra hge; push Not at hge
          by_cases heqT : j₁ + r₀ * c₁ = jT0 + n
          · have h1 := (hr0_prev r₀ le_rfl).1
            rw [heqT, cfac_periodic hw, hjT0_u] at h1; exact hXT h1.symm
          · set t := jT0 + n - j₁
            set r := t / c₁; set d := t % c₁
            have hdiv : r * c₁ + d = t := div_mod_eq
            have hr_lt : r < r₀ := div_lt_of_lt_mul' (by omega)
            have ht_eq : jT0 + n = j₁ + r * c₁ + d := by omega
            by_cases hd0 : d = 0
            · have h1 : cfac w (jT0 + n) k = X := by rw [ht_eq, hd0, Nat.add_zero]; exact (hr0_prev r (by omega)).1
              rw [cfac_periodic hw, hjT0_u] at h1; exact hXT h1.symm
            · exact (htr_X_cyc _ (hr0_prev r (by omega)).1 ((hr0_prev r (by omega)).2 hr_lt)).2.1
                d (by omega) (Nat.mod_lt t hc1_pos)
                (by rw [← ht_eq, cfac_periodic hw, hjT0_u]; exact hT_sp)
        refine ⟨j₁ + r₀ * c₁, by omega, hlt_T0, (hr0_prev r₀ le_rfl).1, bool_eq_not_of_ne hr0_ne, ?_⟩
        intro t ht1 ht2 hEq
        set s := t - j₁; set r := s / c₁; set d := s % c₁
        have hdiv : r * c₁ + d = s := div_mod_eq
        have hr_lt : r < r₀ := div_lt_of_lt_mul' (by omega)
        have hs_eq : t = j₁ + r * c₁ + d := by omega
        by_cases hd0 : d = 0
        · have h1 := (hr0_prev r (by omega)).1
          rw [← Nat.add_zero (j₁ + r * c₁), ← hd0, ← hs_eq, hEq] at h1
          exact hXT h1.symm
        · exact (htr_X_cyc _ (hr0_prev r (by omega)).1 ((hr0_prev r (by omega)).2 hr_lt)).2.1
            d (by omega) (Nat.mod_lt s hc1_pos) (by rw [← hs_eq, hEq]; exact hT_sp)
      rcases hex_x2 with ⟨x₂, hx2_ge, hx2_lt, hx2_u, hx2_a, hx2_noT⟩
      set x₁ := j₀ + a * c₁
      set t₁ := jT1 + b * c₂
      set t₂ := jT0 + n
      -- Notice: j₀ <= x₁ < t₁ < j₁ <= x₂ < t₂ < j₀ + n!
      -- Pick which open arc between xA and the OTHER visit's X-exit contains tA, and take the T-exit in the OTHER arc!
      -- Case A: xA < x₁ (xA is in visit 1 to X) => pair xA with x₂ (in visit 2)!
      --   The two arcs (xA, x₂) and (x₂, xA + n) contain t₁ and t₂ respectively!
      -- Case B: x₁ < xA < j₁ => IMPOSSIBLE! (Wait: every X in [j₀, j₁) is <= x₁!)
      -- Case C: j₁ <= xA < j₀ + n (xA is in visit 2+) => pair x₁ with xA!
      --   Actually: if xA < t₂, then x₁ < t₁ < xA < t₂ < x₁ + n; wait: what if t₂ < xA?
      --   No! Between t₂ = jT0 + n (which takes !aT) and j₀ + n = jT0 + n + m₂, there are NO specials at all!
      have hxA_lt_t2 : xA < t₂ := by
        by_contra hge; push Not at hge
        by_cases heq : xA = t₂
        · rw [heq, cfac_periodic hw, hjT0_u] at hxA_u; exact hXT hxA_u.symm
        · exact (htr_T_go jT0 hjT0_u hjT0_a).2.1 (xA - t₂) (by omega) (by omega)
            (by have hA : jT0 + (xA - t₂) + n = xA := by omega
                rw [← cfac_periodic hw, hA, hxA_u]; exact hX_sp)
      have htA_lt_t2 : tA < t₂ := by
        by_contra hge; push Not at hge
        by_cases heq : tA = t₂
        · rw [heq, show jT0 + n + k = (jT0 + k) + n by omega, hw, hjT0_a] at htA_a
          exact Bool.not_ne_self aT htA_a
        · exact (htr_T_go jT0 hjT0_u hjT0_a).2.1 (tA - t₂) (by omega) (by omega)
            (by have hA : jT0 + (tA - t₂) + n = tA := by omega
                rw [← cfac_periodic hw, hA, htA_u]; exact hT_sp)
      have hxA_not_mid : ¬ (x₁ ≤ xA ∧ xA < j₁) := by
        rintro ⟨h1', h2'⟩
        by_cases heq : xA = x₁
        · rw [heq, hjX_exit] at hxA_a; exact Bool.not_ne_self aX hxA_a
        · by_cases hB : xA < jT1
          · exact hjT1_avoid (xA - x₁) (by omega) (by omega) (by rwa [show x₁ + (xA - x₁) = xA by omega, hxA_u])
          · by_cases hC : xA < t₁
            · set t := xA - jT1; set r := t / c₂; set d := t % c₂
              have hdiv : r * c₂ + d = t := div_mod_eq
              have hr_lt : r < b := div_lt_of_lt_mul' (by omega)
              have ht_eq : xA = jT1 + r * c₂ + d := by omega
              by_cases hd0 : d = 0
              · have h1 := (hb_prev r hr_lt).1; rw [← Nat.add_zero (jT1 + r * c₂), ← hd0, ← ht_eq, hxA_u] at h1
                exact hXT h1
              · exact (htr_T_cyc _ (hb_prev r hr_lt).1 (hb_prev r hr_lt).2).2.1 d (by omega) (Nat.mod_lt t hc2_pos)
                  (by rw [← ht_eq, hxA_u]; exact hX_sp)
            · by_cases heq2 : xA = t₁
              · rw [heq2, hjT_u] at hxA_u; exact hXT hxA_u.symm
              · exact hj1_avoid (xA - t₁) (by omega) (by omega) (by rwa [show t₁ + (xA - t₁) = xA by omega, hxA_u])
      -- Also tA cannot be in [j₀, jT1) or (t₁, j₁)!
      have htA_not_1 : ¬ (j₀ ≤ tA ∧ tA < jT1) := by
        rintro ⟨_, h2'⟩
        by_cases hA : tA < x₁
        · set t := tA - j₀; set r := t / c₁; set d := t % c₁
          have hdiv : r * c₁ + d = t := div_mod_eq
          have hr_lt : r < a := div_lt_of_lt_mul' (by omega)
          have ht_eq : tA = j₀ + r * c₁ + d := by omega
          by_cases hd0 : d = 0
          · have h1 := (ha_prev r hr_lt).1; rw [← Nat.add_zero (j₀ + r * c₁), ← hd0, ← ht_eq, htA_u] at h1
            exact hXT h1.symm
          · exact (htr_X_cyc _ (ha_prev r hr_lt).1 (ha_prev r hr_lt).2).2.1 d (by omega) (Nat.mod_lt t hc1_pos)
              (by rw [← ht_eq, htA_u]; exact hT_sp)
        · by_cases heq : tA = x₁
          · rw [heq, hjX_u] at htA_u; exact hXT htA_u
          · exact hjT1_avoid (tA - x₁) (by omega) (by omega) (by rwa [show x₁ + (tA - x₁) = tA by omega, htA_u])
      have htA_not_2 : ¬ (t₁ ≤ tA ∧ tA < j₁) := by
        rintro ⟨h1', h2'⟩
        by_cases heq : tA = t₁
        · rw [heq, hjT_exit] at htA_a; exact Bool.not_ne_self aT htA_a
        · exact hj1_avoid (tA - t₁) (by omega) (by omega) (by rwa [show t₁ + (tA - t₁) = tA by omega, htA_u])
      -- Now we have EITHER xA < x₁ OR j₁ <= xA < t₂, AND EITHER jT1 <= tA < t₁ OR j₁ < tA < t₂!
      -- Check all 4 cases against interlaced_occurrences!
      have ht2_u : cfac w t₂ k = T := by rw [cfac_periodic hw]; exact hjT0_u
      have ht2_a : w (t₂ + k) = !aT := by
        rw [show t₂ + k = (jT0 + k) + n by omega, hw]; exact hjT0_a
      by_cases hxA_lt : xA < x₁
      · by_cases htA_lt : tA < t₁
        · -- xA < tA < x₂ < t₂ < xA + n
          have h := interlaced_occurrences hn hw hk1 hk2 (by omega : xA < tA) (by omega : tA < x₂)
            (by omega : x₂ < t₂) (by omega : t₂ < xA + n) (hxA_u.trans hx2_u.symm) (htA_u.trans ht2_u.symm)
          rcases h with hU | hV
          · rw [hxA_a, hx2_a] at hU; exact Bool.not_ne_self aX hU.symm
          · rw [htA_a, ht2_a] at hV; exact Bool.not_ne_self aT hV.symm
        · -- tA > j₁; check whether tA < x₂ or x₂ < tA!
          -- Wait: between j₁ and x₂, all specials are X-cycles (no T!), so x₂ < tA!
          have hx2_lt_tA : x₂ < tA := by
            by_contra hle; push Not at hle
            by_cases heq : tA = x₂
            · rw [heq, hx2_u] at htA_u; exact hXT htA_u
            · exact hx2_noT tA (by omega) (by omega) htA_u
          -- xA < t₁ < x₂ < tA < xA + n
          have h := interlaced_occurrences hn hw hk1 hk2 (by omega : xA < t₁) (by omega : t₁ < x₂)
            hx2_lt_tA (by omega : tA < xA + n) (hxA_u.trans hx2_u.symm) (hjT_u.trans htA_u.symm)
          rcases h with hU | hV
          · rw [hxA_a, hx2_a] at hU; exact Bool.not_ne_self aX hU.symm
          · rw [hjT_exit, htA_a] at hV; exact Bool.not_ne_self aT hV
      · -- j₁ <= xA < t₂!
        have hxA_ge : j₁ ≤ xA := by omega
        by_cases htA_lt : tA < t₁
        · -- x₁ < tA < xA < t₂ < x₁ + n
          have h := interlaced_occurrences hn hw hk1 hk2 (by omega : x₁ < tA) (by omega : tA < xA)
            hxA_lt_t2 (by omega : t₂ < x₁ + n) (hjX_u.trans hxA_u.symm) (htA_u.trans ht2_u.symm)
          rcases h with hU | hV
          · rw [hjX_exit, hxA_a] at hU; exact Bool.not_ne_self aX hU
          · rw [htA_a, ht2_a] at hV; exact Bool.not_ne_self aT hV.symm
        · -- j₁ <= tA < t₂ AND j₁ <= xA < t₂!
          have htA_ge : j₁ ≤ tA := by omega
          have hne_xt : xA ≠ tA := by intro h; rw [h, htA_u] at hxA_u; exact hXT hxA_u.symm
          rcases lt_or_gt_of_ne hne_xt with hxt | htx
          · -- x₁ < t₁ < xA < tA < x₁ + n
            have h := interlaced_occurrences hn hw hk1 hk2 (by omega : x₁ < t₁) (by omega : t₁ < xA)
              hxt (by omega : tA < x₁ + n) (hjX_u.trans hxA_u.symm) (hjT_u.trans htA_u.symm)
            rcases h with hU | hV
            · rw [hjX_exit, hxA_a] at hU; exact Bool.not_ne_self aX hU
            · rw [hjT_exit, htA_a] at hV; exact Bool.not_ne_self aT hV
          · -- t₁ < x₁? No: x₁ < t₁ < tA < xA < t₂ < x₁ + n -> use xA and x₁, tA and t₂? Wait: x₁ < tA < xA < t₂ < x₁ + n!!
            have h := interlaced_occurrences hn hw hk1 hk2 (by omega : x₁ < tA) htx
              hxA_lt_t2 (by omega : t₂ < x₁ + n) (hjX_u.trans hxA_u.symm) (htA_u.trans ht2_u.symm)
            rcases h with hU | hV
            · rw [hjX_exit, hxA_a] at hU; exact Bool.not_ne_self aX hU
            · rw [htA_a, ht2_a] at hV; exact Bool.not_ne_self aT hV.symm
    -- Now j₁ = j₀ + n, so a * c₁ + b * c₂ + m₁ + m₂ = n!
    -- Also a >= 1 (since X taking aX occurs in [j₀, j₀ + n)) and b >= 1 (since T taking aT occurs in [j₀, j₀ + n))!
    have ha_pos : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      obtain ⟨xA₀, hxA0_u, hxA0_a⟩ := hex_w X aX hX_sp
      set xA := j₀ + (xA₀ + n - j₀ % n) % n
      have hxA_mod : xA % n = xA₀ % n := by
        simp only [xA]
        have hjlt : j₀ % n < n := Nat.mod_lt j₀ hn0
        have h1 : (j₀ % n + (xA₀ + n - j₀ % n)) % n = xA₀ % n := by
          have : j₀ % n + (xA₀ + n - j₀ % n) = xA₀ + n := by omega
          rw [this, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        simpa [Nat.add_mod] using h1
      have hxA_u : cfac w xA k = X := by rw [← cfac_mod hn0 hw, hxA_mod, cfac_mod hn0 hw, hxA0_u]
      have hxA_a : w (xA + k) = aX := by
        have : w (xA + k) = w (xA₀ + k) := periodic_of_mod_eq hn0 hw (by rw [Nat.add_mod, hxA_mod, ← Nat.add_mod])
        rw [this, hxA0_a]
      have hxA_lt : xA < j₁ := by have := Nat.mod_lt (xA₀ + n - j₀ % n) hn0; omega
      by_cases heq : xA = j₀
      · rw [heq] at hxA_a; rw [ha0, Nat.zero_mul, Nat.add_zero] at hjX_exit
        rw [hjX_exit] at hxA_a; exact Bool.not_ne_self aX hxA_a
      · by_cases hB : xA < jT1
        · exact hjT1_avoid (xA - j₀) (by omega) (by simp [jT1, ha0] at hB; omega)
            (by rw [ha0, Nat.zero_mul, Nat.add_zero, show j₀ + (xA - j₀) = xA by omega, hxA_u]; exact hX_sp)
        · by_cases hC : xA < jT1 + b * c₂
          · set t := xA - jT1; set r := t / c₂; set d := t % c₂
            have hdiv : r * c₂ + d = t := div_mod_eq
            have hr_lt : r < b := div_lt_of_lt_mul' (by omega)
            have ht_eq : xA = jT1 + r * c₂ + d := by omega
            by_cases hd0 : d = 0
            · have h1 := (hb_prev r hr_lt).1; rw [← Nat.add_zero (jT1 + r * c₂), ← hd0, ← ht_eq, hxA_u] at h1
              exact hXT h1
            · exact (htr_T_cyc _ (hb_prev r hr_lt).1 (hb_prev r hr_lt).2).2.1 d (by omega) (Nat.mod_lt t hc2_pos)
                (by rw [← ht_eq, hxA_u]; exact hX_sp)
          · by_cases heq2 : xA = jT1 + b * c₂
            · rw [heq2, hjT_u] at hxA_u; exact hXT hxA_u.symm
            · exact hj1_avoid (xA - (jT1 + b * c₂)) (by omega) (by omega)
                (by rwa [show jT1 + b * c₂ + (xA - (jT1 + b * c₂)) = xA by omega, hxA_u])
    have hb_pos : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      obtain ⟨tA₀, htA0_u, htA0_a⟩ := hex_w T aT hT_sp
      set tA := j₀ + (tA₀ + n - j₀ % n) % n
      have htA_mod : tA % n = tA₀ % n := by
        simp only [tA]
        have hjlt : j₀ % n < n := Nat.mod_lt j₀ hn0
        have h1 : (j₀ % n + (tA₀ + n - j₀ % n)) % n = tA₀ % n := by
          have : j₀ % n + (tA₀ + n - j₀ % n) = tA₀ + n := by omega
          rw [this, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        simpa [Nat.add_mod] using h1
      have htA_u : cfac w tA k = T := by rw [← cfac_mod hn0 hw, htA_mod, cfac_mod hn0 hw, htA0_u]
      have htA_a : w (tA + k) = aT := by
        have : w (tA + k) = w (tA₀ + k) := periodic_of_mod_eq hn0 hw (by rw [Nat.add_mod, htA_mod, ← Nat.add_mod])
        rw [this, htA0_a]
      have htA_lt : tA < j₁ := by have := Nat.mod_lt (tA₀ + n - j₀ % n) hn0; omega
      by_cases hA : tA < j₀ + a * c₁
      · set t := tA - j₀; set r := t / c₁; set d := t % c₁
        have hdiv : r * c₁ + d = t := div_mod_eq
        have hr_lt : r < a := div_lt_of_lt_mul' (by omega)
        have ht_eq : tA = j₀ + r * c₁ + d := by omega
        by_cases hd0 : d = 0
        · have h1 := (ha_prev r hr_lt).1; rw [← Nat.add_zero (j₀ + r * c₁), ← hd0, ← ht_eq, htA_u] at h1
          exact hXT h1.symm
        · exact (htr_X_cyc _ (ha_prev r hr_lt).1 (ha_prev r hr_lt).2).2.1 d (by omega) (Nat.mod_lt t hc1_pos)
            (by rw [← ht_eq, htA_u]; exact hT_sp)
      · by_cases heq : tA = j₀ + a * c₁
        · rw [heq, hjX_u] at htA_u; exact hXT htA_u
        · by_cases hB : tA < jT1
          · exact hjT1_avoid (tA - (j₀ + a * c₁)) (by omega) (by omega)
              (by rwa [show j₀ + a * c₁ + (tA - (j₀ + a * c₁)) = tA by omega, htA_u])
          · by_cases heq2 : tA = jT1
            · rw [heq2] at htA_a; rw [hb0, Nat.zero_mul, Nat.add_zero] at hjT_exit
              rw [hjT_exit] at htA_a; exact Bool.not_ne_self aT htA_a
            · exact hj1_avoid (tA - jT1) (by omega) (by simp [j₁, hb0] at htA_lt; omega)
                (by rw [hb0, Nat.zero_mul, Nat.add_zero, show jT1 + (tA - jT1) = tA by omega, htA_u]; exact hT_sp)
    refine ⟨j₀, a, b, ha_pos, hb_pos, by omega, ?_, ?_, ?_, ?_⟩
    · intro r hr d hd
      have h := (htr_X_cyc (j₀ + r * c₁) (ha_prev r hr).1 (ha_prev r hr).2).2.2 d hd
      rwa [show j₀ + r * c₁ + k + d = j₀ + k + r * c₁ + d by omega] at h
    · intro d hd
      have h := hjT1_walk d hd
      rwa [show j₀ + a * c₁ + k + d = j₀ + k + a * c₁ + d by omega] at h
    · intro r hr d hd
      have h := (htr_T_cyc (jT1 + r * c₂) (hb_prev r hr).1 (hb_prev r hr).2).2.2 d hd
      rwa [show jT1 + r * c₂ + k + d = j₀ + k + a * c₁ + m₁ + r * c₂ + d by omega] at h
    · intro d hd
      have h := hj1_walk d hd
      rwa [show jT1 + b * c₂ + k + d = j₀ + k + a * c₁ + m₁ + b * c₂ + d by omega] at h
  -- Apply hdecomp_w to both f and g!
  obtain ⟨jf, af, bf, haf, hbf, hnf, hf1, hf2, hf3, hf4⟩ := hdecomp_w f hf rfl
  obtain ⟨jg, ag, bg, hag, hbg, hng, hg1, hg2, hg3, hg4⟩ := hdecomp_w g hg hfac
  have hab_eq : af = ag ∧ bf = bg :=
    two_cycles_counts_eq hn hk1 hc1_pos hc2_pos (by omega) (by omega) hov1 hov2 haf hbf hag hbg hnf hng
  rcases hab_eq with ⟨rfl, rfl⟩
  -- Now cfac g (jg + k) n = cfac f (jf + k) n!
  apply conj_of_cfac_n_eq hn0 hf hg (i := jg + k) (j := jf + k)
  rw [cfac_eq_iff]
  intro t ht
  by_cases h1t : t < af * c₁
  · set r := t / c₁; set d := t % c₁
    have hdiv : r * c₁ + d = t := div_mod_eq
    have hr_lt : r < af := div_lt_of_lt_mul' h1t
    have hd_lt : d < c₁ := Nat.mod_lt t hc1_pos
    have ht_eq : t = r * c₁ + d := by omega
    rw [ht_eq]
    have hA : jg + k + (r * c₁ + d) = jg + k + r * c₁ + d := by omega
    have hB : jf + k + (r * c₁ + d) = jf + k + r * c₁ + d := by omega
    rw [hA, hB, hg1 r hr_lt d hd_lt, hf1 r hr_lt d hd_lt]
  · by_cases h2t : t < af * c₁ + m₁
    · set d := t - af * c₁
      have ht_eq : t = af * c₁ + d := by omega
      rw [ht_eq]
      have hA : jg + k + (af * c₁ + d) = jg + k + af * c₁ + d := by omega
      have hB : jf + k + (af * c₁ + d) = jf + k + af * c₁ + d := by omega
      rw [hA, hB, hg2 d (by omega), hf2 d (by omega)]
    · by_cases h3t : t < af * c₁ + m₁ + bf * c₂
      · set s := t - (af * c₁ + m₁); set r := s / c₂; set d := s % c₂
        have hdiv : r * c₂ + d = s := div_mod_eq
        have hr_lt : r < bf := div_lt_of_lt_mul' (by omega)
        have hd_lt : d < c₂ := Nat.mod_lt s hc2_pos
        have ht_eq : t = af * c₁ + m₁ + r * c₂ + d := by omega
        rw [ht_eq]
        have hA : jg + k + (af * c₁ + m₁ + r * c₂ + d) = jg + k + af * c₁ + m₁ + r * c₂ + d := by omega
        have hB : jf + k + (af * c₁ + m₁ + r * c₂ + d) = jf + k + af * c₁ + m₁ + r * c₂ + d := by omega
        rw [hA, hB, hg3 r hr_lt d hd_lt, hf3 r hr_lt d hd_lt]
      · set d := t - (af * c₁ + m₁ + bf * c₂)
        have ht_eq : t = af * c₁ + m₁ + bf * c₂ + d := by omega
        rw [ht_eq]
        have hA : jg + k + (af * c₁ + m₁ + bf * c₂ + d) = jg + k + af * c₁ + m₁ + bf * c₂ + d := by omega
        have hB : jf + k + (af * c₁ + m₁ + bf * c₂ + d) = jf + k + af * c₁ + m₁ + bf * c₂ + d := by omega
        rw [hA, hB, hg4 d (by omega), hf4 d (by omega)]

-- Combine Cases 0, 1, 2 into Proposition prop:reverse-close!
lemma conj_rev_of_revClosed {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t)
    {k : ℕ} (hk1 : 2 * n / 3 - 1 ≤ k) (hk2 : k ≤ n - 1)
    (hrev : ∀ y ∈ facs n f (k + 1), y.reverse ∈ facs n f (k + 1)) :
    ∃ s, ∀ t, revF n f t = f (t + s) := by
  have hn0 : 0 < n := by omega
  have hfac : facs n (revF n f) (k + 1) = facs n f (k + 1) := by
    rw [facs_revF hn0 hf]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hrev x hx
    · intro hy; exact ⟨y.reverse, hrev y hy, List.reverse_reverse y⟩
  have hcard := specials_card_le_two hn hf hk1 hk2
  have hcases : (specials n f k).card = 0 ∨ (specials n f k).card = 1 ∨ (specials n f k).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact conj_of_zero_specials hn0 hf (revF_periodic n f) (by omega) hfac (Finset.card_eq_zero.1 h0)
  · rcases Finset.card_eq_one.1 h1 with ⟨u, hu⟩
    exact conj_of_one_special hn hf (revF_periodic n f) hk1 hk2 hfac hu
  · rcases Finset.card_eq_two.1 h2 with ⟨X, T, hXT, hsp⟩
    exact conj_of_two_specials hn hf (revF_periodic n f) hk1 hk2 hfac hXT hsp

-- Main upper bound for n >= 11!
theorem cpals_le_of_ge_11 {n : ℕ} (hn : 11 ≤ n) {f : ℕ → Bool} (hf : ∀ t, f (t + n) = f t) :
    (cpals n f).card ≤ 5 * n / 3 - 2 := by
  set k₀ := 2 * n / 3 - 1
  by_cases hrev : ∀ y ∈ facs n f (k₀ + 1), y.reverse ∈ facs n f (k₀ + 1)
  · have hconj := conj_rev_of_revClosed hn hf (k := k₀) le_rfl (by omega) hrev
    have hbd := cpals_le_of_conj_rev (by omega) hf hconj
    omega
  · push Not at hrev
    have hbd := cpals_le_of_not_revClosed_at (by omega) hf (k₀ := k₀) (by omega) (by omega) hrev
    omega

-- Section I: Sharpness lower bound for n >= 11

lemma list_rep_pal1 (i : ℕ) :
    (List.replicate i false ++ [true] ++ List.replicate i false) =
    (List.replicate i false ++ [true] ++ List.replicate i false).reverse := by
  simp [List.reverse_append, List.append_assoc]

lemma list_rep_pal2 (i m : ℕ) :
    (List.replicate i false ++ [true] ++ List.replicate m false ++ [true] ++ List.replicate i false) =
    (List.replicate i false ++ [true] ++ List.replicate m false ++ [true] ++ List.replicate i false).reverse := by
  simp [List.reverse_append, List.append_assoc]

lemma count_true_rep1 (i : ℕ) :
    (List.replicate i false ++ [true] ++ List.replicate i false).count true = 1 := by
  simp [List.count_append, List.count_replicate]

lemma count_true_rep2 (i m : ℕ) :
    (List.replicate i false ++ [true] ++ List.replicate m false ++ [true] ++ List.replicate i false).count true = 2 := by
  simp [List.count_append, List.count_replicate]

lemma rep2_eq_iff {i₁ m₁ i₂ m₂ : ℕ}
    (h : List.replicate i₁ false ++ [true] ++ List.replicate m₁ false ++ [true] ++ List.replicate i₁ false =
         List.replicate i₂ false ++ [true] ++ List.replicate m₂ false ++ [true] ++ List.replicate i₂ false) :
    i₁ = i₂ ∧ m₁ = m₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    wlog hlt : i₁ < i₂ generalizing i₁ m₁ i₂ m₂
    · exact this h.symm (Ne.symm hne) (by omega)
    · have hget := congrArg (fun l => l[i₁]?) h
      have hL : (List.replicate i₁ false ++ [true] ++ List.replicate m₁ false ++ [true] ++ List.replicate i₁ false)[i₁]? = some true := by
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
        simp
      have hR : (List.replicate i₂ false ++ [true] ++ List.replicate m₂ false ++ [true] ++ List.replicate i₂ false)[i₁]? = some false := by
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.getElem?_append_left (by simp; omega)]
        simp [hlt]
      rw [hL, hR] at hget
      exact Bool.noConfusion (Option.some.inj hget)
  subst hi
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  exact ⟨rfl, by omega⟩

lemma testBit_one_shiftLeft (p t : ℕ) : (1 <<< p).testBit t = decide (t = p) := by
  rw [Nat.testBit_shiftLeft]
  have h1 : ∀ k, (1 : ℕ).testBit k = decide (k = 0) := by
    intro k
    cases k with
    | zero => decide
    | succ m =>
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hlt : 1 < 2 ^ (m + 1) := Nat.one_lt_two_pow (by omega)
      simp [Nat.div_eq_of_lt hlt]
  rw [h1]
  by_cases h : t = p
  · subst h; simp
  · by_cases hle : p ≤ t
    · simp [h, hle, show t - p ≠ 0 by omega]
    · simp [h, hle]

lemma getElem_rep1 (i k : ℕ) (hk : k < (List.replicate i false ++ [true] ++ List.replicate i false).length) :
    (List.replicate i false ++ [true] ++ List.replicate i false)[k] = decide (k = i) := by
  by_cases h1 : k < i
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [show k ≠ i by omega]
  · by_cases h2 : k = i
    · subst h2
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp [show k ≠ i by omega]

lemma getElem_rep2 (i m k : ℕ)
    (hk : k < (List.replicate i false ++ [true] ++ List.replicate m false ++ [true] ++ List.replicate i false).length) :
    (List.replicate i false ++ [true] ++ List.replicate m false ++ [true] ++ List.replicate i false)[k] =
      (decide (k = i) || decide (k = i + 1 + m)) := by
  by_cases h1 : k < i
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [show k ≠ i by omega, show k ≠ i + 1 + m by omega]
  · by_cases h2 : k = i
    · subst h2
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
          List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · by_cases h3 : k < i + 1 + m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp [show k ≠ i by omega, show k ≠ i + 1 + m by omega]
      · by_cases h4 : k = i + 1 + m
        · subst h4
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp [show k ≠ i by omega, show k ≠ i + 1 + m by omega]

lemma lower_bound_xyz {x y z : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) :
    2 * x + 2 * y + z + 4 ≤ a (x + y + z + 3) := by
  set n := x + y + z + 3
  set p₁ := x
  set p₂ := x + 1 + y
  set p₃ := x + 1 + y + 1 + z
  set w := (1 <<< p₁) ||| (1 <<< p₂) ||| (1 <<< p₃)
  have hw_lt : w < 2 ^ n := by
    have h1 : 1 <<< p₁ < 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 1 <<< p₂ < 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    have h3 : 1 <<< p₃ < 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3
  have hw_bit : ∀ t, w.testBit t = (decide (t = p₁) || decide (t = p₂) || decide (t = p₃)) := by
    intro t
    simp only [w, Nat.testBit_or, testBit_one_shiftLeft]
  have hmem_pals : ∀ l, (∃ i < n, ∃ m, 1 ≤ m ∧ m ≤ n ∧ factor n w i m = l) → l = l.reverse → l ∈ pals n w := by
    intro l ⟨i, hi, m, hm1, hm2, heq⟩ hrev
    simp only [pals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc, Prod.exists]
    exact ⟨⟨i, m, ⟨hi, hm1, hm2⟩, heq⟩, hrev⟩
  let S₀ := (Finset.Icc 1 z).image (fun i => List.replicate i false)
  let S₁ := (Finset.range (y + 1)).image (fun i => List.replicate i false ++ [true] ++ List.replicate i false)
  let Sx := (Finset.range (y + 1)).image (fun i => List.replicate i false ++ [true] ++ List.replicate x false ++ [true] ++ List.replicate i false)
  let Sy := (Finset.range (x + 1)).image (fun i => List.replicate i false ++ [true] ++ List.replicate y false ++ [true] ++ List.replicate i false)
  let Sz := (Finset.range (x + 1)).image (fun i => List.replicate i false ++ [true] ++ List.replicate z false ++ [true] ++ List.replicate i false)
  have hS0_sub : S₀ ⊆ pals n w := by
    intro l hl
    rcases Finset.mem_image.1 hl with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.1 hi with ⟨hi1, hiz⟩
    refine hmem_pals _ ⟨p₂ + 1, by omega, i, hi1, by omega, ?_⟩ (by simp)
    apply List.ext_getElem
    · simp [factor]
    · intro k hk1 hk2
      simp only [factor, List.length_map, List.length_range] at hk1
      simp only [factor, List.getElem_map, List.getElem_range, List.getElem_replicate, hw_bit]
      rw [Nat.mod_eq_of_lt (by omega)]
      simp [show p₂ + 1 + k ≠ p₁ by omega, show p₂ + 1 + k ≠ p₂ by omega, show p₂ + 1 + k ≠ p₃ by omega]
  have hS1_sub : S₁ ⊆ pals n w := by
    intro l hl
    rcases Finset.mem_image.1 hl with ⟨i, hi, rfl⟩
    have hiy : i ≤ y := by have := Finset.mem_range.1 hi; omega
    refine hmem_pals _ ⟨p₂ - i, by omega, 2 * i + 1, by omega, by omega, ?_⟩ (list_rep_pal1 i)
    apply List.ext_getElem
    · simp [factor]; omega
    · intro k hk1 hk2
      simp only [factor, List.length_map, List.length_range] at hk1
      rw [getElem_rep1 i k hk2]
      simp only [factor, List.getElem_map, List.getElem_range, hw_bit]
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hk_eq : k = i
      · subst hk_eq; simp [show p₂ - k + k = p₂ by omega]
      · simp [hk_eq, show p₂ - i + k ≠ p₁ by omega, show p₂ - i + k ≠ p₂ by omega, show p₂ - i + k ≠ p₃ by omega]
  have hSx_sub : Sx ⊆ pals n w := by
    intro l hl
    rcases Finset.mem_image.1 hl with ⟨i, hi, rfl⟩
    have hiy : i ≤ y := by have := Finset.mem_range.1 hi; omega
    refine hmem_pals _ ⟨p₃ - i, by omega, 2 * i + x + 2, by omega, by omega, ?_⟩ (list_rep_pal2 i x)
    apply List.ext_getElem
    · simp [factor]; omega
    · intro k hk1 hk2
      simp only [factor, List.length_map, List.length_range] at hk1
      rw [getElem_rep2 i x k hk2]
      simp only [factor, List.getElem_map, List.getElem_range, hw_bit]
      by_cases hk_le : k ≤ i
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hk_eq : k = i
        · subst hk_eq; simp [show p₃ - k + k = p₃ by omega]
        · simp [hk_eq, show k ≠ i + 1 + x by omega, show p₃ - i + k ≠ p₁ by omega,
                show p₃ - i + k ≠ p₂ by omega, show p₃ - i + k ≠ p₃ by omega]
      · have hmod : (p₃ - i + k) % n = k - i - 1 := by
          have : p₃ - i + k = (k - i - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        by_cases hk_eq : k = i + 1 + x
        · subst hk_eq; simp [show i + 1 + x - i - 1 = p₁ by omega]
        · simp [hk_eq, show k ≠ i by omega, show k - i - 1 ≠ p₁ by omega,
                show k - i - 1 ≠ p₂ by omega, show k - i - 1 ≠ p₃ by omega]
  have hSy_sub : Sy ⊆ pals n w := by
    intro l hl
    rcases Finset.mem_image.1 hl with ⟨i, hi, rfl⟩
    have hix : i ≤ x := by have := Finset.mem_range.1 hi; omega
    refine hmem_pals _ ⟨p₁ - i, by omega, 2 * i + y + 2, by omega, by omega, ?_⟩ (list_rep_pal2 i y)
    apply List.ext_getElem
    · simp [factor]; omega
    · intro k hk1 hk2
      simp only [factor, List.length_map, List.length_range] at hk1
      rw [getElem_rep2 i y k hk2]
      simp only [factor, List.getElem_map, List.getElem_range, hw_bit]
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hk1' : k = i
      · subst hk1'; simp [show p₁ - k + k = p₁ by omega]
      · by_cases hk2' : k = i + 1 + y
        · subst hk2'; simp [show p₁ - i + (i + 1 + y) = p₂ by omega]
        · simp [hk1', hk2', show p₁ - i + k ≠ p₁ by omega, show p₁ - i + k ≠ p₂ by omega, show p₁ - i + k ≠ p₃ by omega]
  have hSz_sub : Sz ⊆ pals n w := by
    intro l hl
    rcases Finset.mem_image.1 hl with ⟨i, hi, rfl⟩
    have hix : i ≤ x := by have := Finset.mem_range.1 hi; omega
    refine hmem_pals _ ⟨p₂ - i, by omega, 2 * i + z + 2, by omega, by omega, ?_⟩ (list_rep_pal2 i z)
    apply List.ext_getElem
    · simp [factor]; omega
    · intro k hk1 hk2
      simp only [factor, List.length_map, List.length_range] at hk1
      rw [getElem_rep2 i z k hk2]
      simp only [factor, List.getElem_map, List.getElem_range, hw_bit]
      by_cases hk_le : k ≤ i + 1 + z
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hk1' : k = i
        · subst hk1'; simp [show p₂ - k + k = p₂ by omega]
        · by_cases hk2' : k = i + 1 + z
          · subst hk2'; simp [show p₂ - i + (i + 1 + z) = p₃ by omega]
          · simp [hk1', hk2', show p₂ - i + k ≠ p₁ by omega, show p₂ - i + k ≠ p₂ by omega, show p₂ - i + k ≠ p₃ by omega]
      · have hmod : (p₂ - i + k) % n = k - i - 1 - z - 1 := by
          have : p₂ - i + k = (k - i - 1 - z - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        simp [show k ≠ i by omega, show k ≠ i + 1 + z by omega,
              show k - i - 1 - z - 1 ≠ p₁ by omega, show k - i - 1 - z - 1 ≠ p₂ by omega,
              show k - i - 1 - z - 1 ≠ p₃ by omega]
  -- Compute cardinalities and pairwise disjointness of S₀, S₁, Sx, Sy, Sz
  have hc0 : S₀.card = z := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := congrArg List.length h; simpa using this)]
    simp
  have hc1 : S₁.card = y + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := congrArg List.length h; simp at this; omega)]
    exact Finset.card_range _
  have hcx : Sx.card = y + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := congrArg List.length h; simp at this; omega)]
    exact Finset.card_range _
  have hcy : Sy.card = x + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := congrArg List.length h; simp at this; omega)]
    exact Finset.card_range _
  have hcz : Sz.card = x + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := congrArg List.length h; simp at this; omega)]
    exact Finset.card_range _
  have hd_xy : Disjoint Sx Sy := by
    rw [Finset.disjoint_left]; intro l h1 h2
    rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
    have := (rep2_eq_iff heq).2; omega
  have hd_xz : Disjoint Sx Sz := by
    rw [Finset.disjoint_left]; intro l h1 h2
    rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
    have := (rep2_eq_iff heq).2; omega
  have hd_yz : Disjoint Sy Sz := by
    rw [Finset.disjoint_left]; intro l h1 h2
    rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
    have := (rep2_eq_iff heq).2; omega
  have h2_card : (Sx ∪ Sy ∪ Sz).card = (y + 1) + (x + 1) + (x + 1) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd_xz, hd_yz⟩),
        Finset.card_union_of_disjoint hd_xy, hcx, hcy, hcz]
  have hd_12 : Disjoint S₁ (Sx ∪ Sy ∪ Sz) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
    have hc := count_true_rep1 i
    rcases Finset.mem_union.1 h2 with h2' | h2z
    · rcases Finset.mem_union.1 h2' with h2x | h2y
      · rcases Finset.mem_image.1 h2x with ⟨j, _, heq⟩; rw [← heq, count_true_rep2] at hc; omega
      · rcases Finset.mem_image.1 h2y with ⟨j, _, heq⟩; rw [← heq, count_true_rep2] at hc; omega
    · rcases Finset.mem_image.1 h2z with ⟨j, _, heq⟩; rw [← heq, count_true_rep2] at hc; omega
  have hd_012 : Disjoint S₀ (S₁ ∪ (Sx ∪ Sy ∪ Sz)) := by
    rw [Finset.disjoint_left]; intro l h0 h12
    rcases Finset.mem_image.1 h0 with ⟨i, _, rfl⟩
    have hc : (List.replicate i false).count true = 0 := by simp [List.count_replicate]
    rcases Finset.mem_union.1 h12 with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨j, _, heq⟩; rw [← heq, count_true_rep1] at hc; omega
    · rcases Finset.mem_union.1 h2 with h2' | h2z
      · rcases Finset.mem_union.1 h2' with h2x | h2y
        · rcases Finset.mem_image.1 h2x with ⟨j, _, heq⟩; rw [← heq, count_true_rep2] at hc; omega
        · rcases Finset.mem_image.1 h2y with ⟨j, _, heq⟩; rw [← heq, count_true_rep2] at hc; omega
      · rcases Finset.mem_image.1 h2z with ⟨j, _, heq⟩; rw [← heq, count_true_rep2] at hc; omega
  have hall_sub : S₀ ∪ (S₁ ∪ (Sx ∪ Sy ∪ Sz)) ⊆ pals n w :=
    Finset.union_subset hS0_sub (Finset.union_subset hS1_sub (Finset.union_subset (Finset.union_subset hSx_sub hSy_sub) hSz_sub))
  have hcard_pals : 2 * x + 2 * y + z + 4 ≤ (pals n w).card := by
    have h1 := Finset.card_le_card hall_sub
    rw [Finset.card_union_of_disjoint hd_012, Finset.card_union_of_disjoint hd_12, hc0, hc1, h2_card] at h1
    omega
  exact le_trans hcard_pals (Finset.le_sup (f := fun w => (pals n w).card) (Finset.mem_range.2 hw_lt))

theorem a_eq_of_ge_11 {n : ℕ} (hn : 11 ≤ n) : a n = 5 * n / 3 - 2 := by
  apply le_antisymm
  · rw [a]
    apply Finset.sup_le
    intro w _
    rw [← cpals_bitW]
    exact cpals_le_of_ge_11 hn (bitW_periodic n w)
  · set t := n / 3
    set s := n % 3
    have hdiv : 3 * t + s = n := Nat.div_add_mod n 3
    have hs : s < 3 := Nat.mod_lt n (by omega)
    interval_cases s
    · have h := lower_bound_xyz (x := t - 2) (y := t - 1) (z := t) (by omega) (by omega) (by omega)
      have hn' : t - 2 + (t - 1) + t + 3 = n := by omega
      rw [hn'] at h; omega
    · have h := lower_bound_xyz (x := t - 2) (y := t - 1) (z := t + 1) (by omega) (by omega) (by omega)
      have hn' : t - 2 + (t - 1) + (t + 1) + 3 = n := by omega
      rw [hn'] at h; omega
    · have h := lower_bound_xyz (x := t - 2) (y := t) (z := t + 1) (by omega) (by omega) (by omega)
      have hn' : t - 2 + t + (t + 1) + 3 = n := by omega
      rw [hn'] at h; omega

-- Section J: Small cases n = 1..10 and main generating function + recurrence

-- Fast Bool predicate certifying either conjugate-to-reverse (<= 3n/2) or Fac_{k₀+1} not rev-closed (<= n + k₀ - 1)!
def smallCheck (n k₀ w : ℕ) : Bool :=
  (List.range n).any (fun s => (List.range n).all (fun t =>
    w.testBit (n - 1 - t) == w.testBit ((t + s) % n))) ||
  (List.range n).any (fun i => (List.range n).all (fun j =>
    (List.range (k₀ + 1)).any (fun t =>
      w.testBit ((i + k₀ - t) % n) != w.testBit ((j + t) % n))))

lemma pals_le_of_smallCheck {n k₀ w : ℕ} (hn : 2 ≤ n) (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n - 1)
    (hchk : smallCheck n k₀ w = true) :
    (pals n w).card ≤ max (3 * n / 2) (n + (k₀ - 1)) := by
  have hn0 : 0 < n := by omega
  rw [← cpals_bitW]
  simp only [smallCheck, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨s, _, hs⟩ | ⟨i, hi, hnot⟩
  · apply le_trans _ (le_max_left _ _)
    apply cpals_le_of_conj_rev hn0 (bitW_periodic n w)
    refine ⟨s, fun t => ?_⟩
    simp only [revF, bitW]
    have ht : t % n < n := Nat.mod_lt t hn0
    have h1 := hs (t % n) ht
    have h2 : (n - 1 - t % n) % n = n - 1 - t % n := Nat.mod_eq_of_lt (by omega)
    rw [h2, h1]
    congr 1; simp [Nat.add_mod]
  · apply le_trans _ (le_max_right _ _)
    apply cpals_le_of_not_revClosed_at hn (bitW_periodic n w) hk₀1 hk₀n
    refine ⟨cfac (bitW n w) i (k₀ + 1), cfac_mem_facs hn0 (bitW_periodic n w) i (k₀ + 1), ?_⟩
    intro hmem
    rcases (mem_facs_iff hn0 (bitW_periodic n w)).1 hmem with ⟨j, hj⟩
    rcases hnot (j % n) (Nat.mod_lt j hn0) with ⟨t, ht, hne⟩
    apply hne
    have hget := congrArg (fun l => l[t]?) hj
    rw [List.getElem?_eq_getElem (by simp [cfac_length]; omega : t < (cfac (bitW n w) j (k₀ + 1)).length),
        List.getElem?_eq_getElem (by simp [cfac_length]; omega : t < (cfac (bitW n w) i (k₀ + 1)).reverse.length),
        List.getElem_reverse, cfac_getElem, cfac_getElem] at hget
    simp only [Option.some.injEq, cfac_length, bitW] at hget
    have hidx1 : i + (k₀ + 1 - 1 - t) = i + k₀ - t := by omega
    have hidx2 : (j % n + t) % n = (j + t) % n := by simp [Nat.add_mod]
    rw [hidx2, ← hidx1]
    exact hget.symm

-- Bit-complement symmetry cuts checking 2^n in half (w < 2^(n-1) with top bit 0)!
lemma pals_compl_card (n w : ℕ) (hn : 0 < n) :
    (pals n (w ^^^ (2 ^ n - 1))).card = (pals n w).card := by
  set M := 2 ^ n - 1
  have hbit : ∀ k < n, (w ^^^ M).testBit k = !(w.testBit k) := by
    intro k hk
    rw [Nat.testBit_xor]
    have hM : M.testBit k = true := by
      simp [M, Nat.testBit_two_pow_sub_one, hk]
    simp [hM]
  have hfac : ∀ i m, factor n (w ^^^ M) i m = (factor n w i m).map (!·) := by
    intro i m
    simp only [factor, List.map_map]
    apply List.map_congr_left
    intro k _
    exact hbit ((i + k) % n) (Nat.mod_lt _ hn)
  have heq : pals n (w ^^^ M) = (pals n w).image (List.map (!·)) := by
    ext l
    simp only [pals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨⟨i, m, hrange, rfl⟩, hrev⟩
      refine ⟨factor n w i m, ⟨⟨i, m, hrange, rfl⟩, ?_⟩, (hfac i m).symm⟩
      rw [hfac, ← List.map_reverse] at hrev
      exact List.map_injective_iff.2 Bool.not_injective hrev
    · rintro ⟨x, ⟨⟨i, m, hrange, rfl⟩, hrev⟩, rfl⟩
      refine ⟨⟨i, m, hrange, hfac i m⟩, ?_⟩
      rw [← List.map_reverse, ← hrev]
  rw [heq, Finset.card_image_of_injective _ (List.map_injective_iff.2 Bool.not_injective)]

-- Binary-tree checker over [base, base + 2^d) with recursion depth d (avoids maxRecDepth!)
def checkPow (d base : ℕ) (p : ℕ → Bool) : Bool :=
  match d with
  | 0 => p base
  | d + 1 => checkPow d base p && checkPow d (base + 2 ^ d) p

lemma checkPow_spec (d base : ℕ) (p : ℕ → Bool) (h : checkPow d base p = true) :
    ∀ w, base ≤ w → w < base + 2 ^ d → p w = true := by
  induction d generalizing base with
  | zero =>
    intro w h1 h2
    have : w = base := by omega
    subst this; exact h
  | succ d ih =>
    simp only [checkPow, Bool.and_eq_true] at h
    intro w h1 h2
    rw [Nat.pow_succ, Nat.mul_two] at h2
    by_cases hmid : w < base + 2 ^ d
    · exact ih base h.1 w h1 hmid
    · exact ih (base + 2 ^ d) h.2 w (by omega) (by omega)

lemma a_le_of_half_smallCheck {n k₀ B : ℕ} (hn : 2 ≤ n) (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n - 1)
    (hB1 : 3 * n / 2 ≤ B) (hB2 : n + (k₀ - 1) ≤ B)
    (hall : checkPow (n - 1) 0 (fun w => smallCheck n k₀ w) = true) :
    a n ≤ B := by
  have hn0 : 0 < n := by omega
  have hall' : ∀ w < 2 ^ (n - 1), smallCheck n k₀ w = true := fun w hw =>
    checkPow_spec (n - 1) 0 _ hall w (Nat.zero_le w) (by simpa using hw)
  rw [a]
  apply Finset.sup_le
  intro w hw
  have hw_lt : w < 2 ^ n := Finset.mem_range.1 hw
  by_cases hhalf : w < 2 ^ (n - 1)
  · have h := pals_le_of_smallCheck hn hk₀1 hk₀n (hall' w hhalf)
    omega
  · set M := 2 ^ n - 1
    set w' := w ^^^ M
    have hw'_lt : w' < 2 ^ (n - 1) := by
      have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
      have hlt_n : w' < 2 ^ n := Nat.xor_lt_two_pow hw_lt (by omega)
      have htop : w'.testBit (n - 1) = false := by
        rw [Nat.testBit_xor]
        have hM : M.testBit (n - 1) = true := by simp [M, Nat.testBit_two_pow_sub_one]; omega
        have hwtop : w.testBit (n - 1) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : w / 2 ^ (n - 1) = 1 := by
            have h1 : 1 ≤ w / 2 ^ (n - 1) := Nat.div_pos (by omega) (Nat.two_pow_pos _)
            have h2 : w / 2 ^ (n - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            omega
          simp [hdiv]
        simp [hM, hwtop]
      by_contra hge; push Not at hge
      have hdiv : w' / 2 ^ (n - 1) = 1 := by
        have h1 : 1 ≤ w' / 2 ^ (n - 1) := Nat.div_pos hge (Nat.two_pow_pos _)
        have h2 : w' / 2 ^ (n - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv] at htop
      simp at htop
    rw [← pals_compl_card n w hn0]
    have h := pals_le_of_smallCheck hn hk₀1 hk₀n (hall' w' hw'_lt)
    change (pals n w').card ≤ B
    omega

-- Fast witness-list lower bound for small n (avoids building full Finset in kernel)
def palWitnessCheck (n w : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.all fun p => decide (p.1 < n) && decide (1 ≤ p.2) && decide (p.2 ≤ n) &&
    (factor n w p.1 p.2 == (factor n w p.1 p.2).reverse)) &&
  (L.map fun p => factor n w p.1 p.2).Nodup

lemma a_ge_of_witnesses {n w : ℕ} (hw : w < 2 ^ n) (L : List (ℕ × ℕ))
    (hchk : palWitnessCheck n w L = true) : L.length ≤ a n := by
  simp only [palWitnessCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hnodup⟩
  set S := (L.map fun p => factor n w p.1 p.2).toFinset
  have hsub : S ⊆ pals n w := by
    intro l hl
    rw [List.mem_toFinset, List.mem_map] at hl
    rcases hl with ⟨p, hpL, rfl⟩
    have hp := hall p hpL
    simp only [pals, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨p, ⟨hp.1.1.1, hp.1.1.2, hp.1.2⟩, rfl⟩, hp.2⟩
  have hcard : S.card = L.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  calc L.length = S.card := hcard.symm
    _ ≤ (pals n w).card := Finset.card_le_card hsub
    _ ≤ a n := Finset.le_sup (f := fun w => (pals n w).card) (Finset.mem_range.2 hw)

-- Explicit palindrome lists for w = 1 (b a^{n-1}, gives (3n-1)/2 pals for odd n) and w = 3 (b^2 a^{n-2}, gives 3n/2 pals for even n)
def witnessOdd (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n - 1)).map fun j => (1, j + 1)) ++
  ((List.range ((n + 1) / 2)).map fun j => ((n - j) % n, 2 * j + 1))

def witnessEven (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n - 2)).map fun j => (2, j + 1)) ++
  [(0, 1), (1, n)] ++
  ((List.range (n / 2)).map fun j => ((n - j) % n, 2 * j + 2))

lemma a_1 : a 1 = 1 := by decide
lemma a_2 : a 2 = 2 := by decide
lemma a_3 : a 3 = 4 := by decide
lemma a_4 : a 4 = 6 := by decide

lemma a_5 : a 5 = 7 := by
  apply le_antisymm
  · exact a_le_of_half_smallCheck (n := 5) (k₀ := 3) (B := 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact a_ge_of_witnesses (n := 5) (w := 1) (by omega) (witnessOdd 5) (by decide)

lemma a_6 : a 6 = 9 := by
  apply le_antisymm
  · exact a_le_of_half_smallCheck (n := 6) (k₀ := 3) (B := 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact a_ge_of_witnesses (n := 6) (w := 3) (by omega) (witnessEven 6) (by decide)

lemma a_7 : a 7 = 10 := by
  apply le_antisymm
  · exact a_le_of_half_smallCheck (n := 7) (k₀ := 3) (B := 10) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact a_ge_of_witnesses (n := 7) (w := 1) (by omega) (witnessOdd 7) (by decide)

lemma a_8 : a 8 = 12 := by
  apply le_antisymm
  · exact a_le_of_half_smallCheck (n := 8) (k₀ := 4) (B := 12) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact a_ge_of_witnesses (n := 8) (w := 3) (by omega) (witnessEven 8) (by decide)

lemma a_9 : a 9 = 13 := by
  apply le_antisymm
  · exact a_le_of_half_smallCheck (n := 9) (k₀ := 5) (B := 13) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact a_ge_of_witnesses (n := 9) (w := 1) (by omega) (witnessOdd 9) (by decide)

lemma a_10 : a 10 = 15 := by
  apply le_antisymm
  · exact a_le_of_half_smallCheck (n := 10) (k₀ := 5) (B := 15) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact a_ge_of_witnesses (n := 10) (w := 3) (by omega) (witnessEven 10) (by decide)

-- Final theorem!
open PowerSeries in
theorem main_proved :
    (∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4)) ∧
    mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((X - 1) ^ 2 * (X ^ 2 + X + 1)) =
      (X * (X ^ 13 - X ^ 12 + X ^ 11 - X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 - X ^ 6 + X ^ 3 +
        2 * X ^ 2 + X + 1) : PowerSeries ℤ) := by
  have hrec_nat : ∀ n : ℕ, 14 < n → a n + a (n - 4) = a (n - 1) + a (n - 3) := by
    intro n hn
    rw [a_eq_of_ge_11 (by omega), a_eq_of_ge_11 (by omega), a_eq_of_ge_11 (by omega), a_eq_of_ge_11 (by omega)]
    have h3 : 5 * n / 3 = 5 * (n - 3) / 3 + 5 := by
      have : 5 * n = 5 * (n - 3) + 5 * 3 := by omega
      rw [this, Nat.add_mul_div_right _ _ (by omega)]
    have h4 : 5 * (n - 1) / 3 = 5 * (n - 4) / 3 + 5 := by
      have : 5 * (n - 1) = 5 * (n - 4) + 5 * 3 := by omega
      rw [this, Nat.add_mul_div_right _ _ (by omega)]
    omega
  have hrec : ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
    intro n hn
    have h := hrec_nat n hn
    omega
  refine ⟨hrec, ?_⟩
  set A : ℕ → ℤ := fun n => if n = 0 then 0 else (a n : ℤ)
  have hD : ((X - 1) ^ 2 * (X ^ 2 + X + 1) : PowerSeries ℤ) = 1 - X - X ^ 3 + X ^ 4 := by ring
  have hN : (X * (X ^ 13 - X ^ 12 + X ^ 11 - X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 - X ^ 6 + X ^ 3 +
        2 * X ^ 2 + X + 1) : PowerSeries ℤ) =
      X + X ^ 2 + C 2 * X ^ 3 + X ^ 4 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 := by
    have hC2 : (C 2 : PowerSeries ℤ) = 2 := by simp
    rw [hC2]; ring
  rw [hD, hN]
  ext n
  have hcoeff_mul_pow : ∀ k n : ℕ,
      (coeff n) (mk A * X ^ k) = if k ≤ n then A (n - k) else 0 := by
    intro k
    induction k with
    | zero =>
      intro n; simp [coeff_mk]
    | succ k ih =>
      intro n
      have hpow : mk A * X ^ (k + 1) = X * (mk A * X ^ k) := by ring
      rw [hpow]
      cases n with
      | zero => simp [coeff_zero_X_mul]
      | succ m =>
        rw [coeff_succ_X_mul, ih m]
        have h1 : k + 1 ≤ m + 1 ↔ k ≤ m := by omega
        have h2 : m + 1 - (k + 1) = m - k := by omega
        simp [h1, h2]
  have hmul : (coeff n) (mk A * (1 - X - X ^ 3 + X ^ 4)) =
      A n - (if 1 ≤ n then A (n - 1) else 0) - (if 3 ≤ n then A (n - 3) else 0) +
      (if 4 ≤ n then A (n - 4) else 0) := by
    have hsplit : mk A * (1 - X - X ^ 3 + X ^ 4) =
        mk A - mk A * X ^ 1 - mk A * X ^ 3 + mk A * X ^ 4 := by ring
    rw [hsplit, map_add, map_sub, map_sub, coeff_mk, hcoeff_mul_pow 1 n, hcoeff_mul_pow 3 n, hcoeff_mul_pow 4 n]
  rw [hmul]
  have hcoeff_pow : ∀ k : ℕ, (coeff n) (X ^ k : PowerSeries ℤ) = if n = k then 1 else 0 := fun k => coeff_X_pow n k
  have hcoeff_X : (coeff n) (X : PowerSeries ℤ) = if n = 1 then 1 else 0 := coeff_X n
  have hcoeff_2X3 : (coeff n) (C 2 * X ^ 3 : PowerSeries ℤ) = if n = 3 then 2 else 0 := by
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
  simp only [map_add, map_sub, hcoeff_2X3, hcoeff_pow, hcoeff_X]
  by_cases hn15 : n < 15
  · have hA11 : a 11 = 16 := a_eq_of_ge_11 (by omega)
    have hA12 : a 12 = 18 := a_eq_of_ge_11 (by omega)
    have hA13 : a 13 = 19 := a_eq_of_ge_11 (by omega)
    have hA14 : a 14 = 21 := a_eq_of_ge_11 (by omega)
    interval_cases n <;> simp [A, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, hA11, hA12, hA13, hA14]
  · have hge : 14 < n := by omega
    have h1 := hrec n hge
    have hAn : A n = (a n : ℤ) := by simp [A, show n ≠ 0 by omega]
    have hAn1 : A (n - 1) = (a (n - 1) : ℤ) := by simp [A, show n - 1 ≠ 0 by omega]
    have hAn3 : A (n - 3) = (a (n - 3) : ℤ) := by simp [A, show n - 3 ≠ 0 by omega]
    have hAn4 : A (n - 4) = (a (n - 4) : ℤ) := by simp [A, show n - 4 ≠ 0 by omega]
    rw [hAn, if_pos (by omega : 1 ≤ n), hAn1, if_pos (by omega : 3 ≤ n), hAn3,
        if_pos (by omega : 4 ≤ n), hAn4]
    simp only [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega,
      show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega,
      ↓reduceIte]
    omega

end OMA.P_oeis_a247000_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a247000_c2.main :=
  OMA.P_oeis_a247000_c2.main_proved
