import OMAStatements.S_mo_508368_c3

/-!
Proof of `OMA.S_mo_508368_c3.main` for MathOverflow 508368.

The exact layer-size recurrence `g n k = n * layers k (n - 1) 1` and its
`Forest` counting bijection are reused from `mo-508368-c2`.
From that recurrence we prove:
1. Exact values `g n 1 = n` and `g n (n - 1) = n ^ (n - 1)` (Cayley's formula
   via the binomial identity on `layers`), plus monotonicity in `k`.
2. Sharp upper bound on `log g(n, k)` via the finite exponential-tower majorant
   `∑ m ≤ M, layers k m a / m! * r^m ≤ exp (a * S k r)` evaluated at
   `r = log^[k-1] n - 2 * log^[k] n`.
3. Matching sharp lower bound on `log g(n, k)` via a single explicit layer
   profile `m_i = ⌈n / ∏_{j=i}^{k-1} log^[j] n⌉` (`1 ≤ i ≤ k - 1`) and
   `m_k = (n - 1) - ∑ m_i`, together with elementary Stirling bounds.
4. Uniform sharp bounds across all `2 ≤ k ≤ n - 1` by combining the `k = 2`
   asymptotic with monotonicity and Cayley's upper bound.
-/

namespace OMA.P_mo_508368_c3

open Finset Function Filter Topology OMA.S_mo_508368_c3

section LayerCount

-- Reused from mo-508368-c2: layer-size recurrence and Forest bijection.
def layers : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => if m = 0 then 1 else 0
  | k + 1, m, a => ∑ j ∈ Finset.range (m + 1),
      m.choose j * a ^ j * layers k (m - j) j

variable {X : Type} [DecidableEq X] [Fintype X] {U T : Finset X}

def Forest (k : ℕ) (U A : Finset X) : Finset (X → X) :=
  {f | (∀ x ∉ U, f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ A) ∧ ∀ x, f^[k] x ∉ U}

omit [Fintype X] in
private theorem shorten (f : X → X) (hf : ∀ x ∉ U, f x = x) (step : ∀ x, f x ∈ U ↔ x ∈ U \ T)
    (i : ℕ) (x : X) : f^[i + 1] x ∈ U ↔ (T.piecewise id f)^[i] x ∈ U \ T := by
  induction i generalizing x with
  | zero => exact step x
  | succ i ih =>
    by_cases h : x ∈ T
    · have ho : f x ∉ U := by simp [step, h]
      rw [iterate_succ_apply, iterate_fixed (hf _ ho),
        iterate_fixed (show T.piecewise id f x = x by simp [h])]
      simp [ho, h]
    · rw [iterate_succ_apply, ih, iterate_succ_apply (T.piecewise id f),
        T.piecewise_eq_of_notMem _ _ h]

private theorem forest_card (k : ℕ) (U A : Finset X) (ha : Disjoint U A) :
    (Forest k U A).card = layers k U.card A.card := by
  induction k generalizing U A with
  | zero =>
    rw [layers]
    split_ifs with h
    · rw [card_eq_zero.mp h]
      exact card_eq_one.mpr ⟨id, by ext; simp [Forest, funext_iff]⟩
    · simp [Forest, ← eq_empty_iff_forall_notMem, card_eq_zero.not.mp h]
  | succ k ih =>
    rw [layers, card_eq_sum_card_fiberwise (f := fun f => {x ∈ U | f x ∉ U}) (t := U.powerset)
      fun _ _ => by simp [-coe_powerset]]
    trans ∑ T ∈ U.powerset, A.card ^ T.card * layers k (U.card - T.card) T.card
    · refine sum_congr rfl fun T hT => ?_
      rw [mem_powerset] at hT
      rw [← card_sdiff_of_subset hT, ← ih _ _ sdiff_disjoint,
        show A.card ^ T.card = (Fintype.piFinset fun x => if x ∈ T then A else {x}).card by
          simp [apply_ite card, prod_ite_mem], ← card_product]
      refine card_bij (fun f _ => (T.piecewise f id, T.piecewise id f)) (fun f h => ?_)
        (fun a _ b _ h => ?_) (fun z h => ?_)
      · obtain ⟨h, e⟩ := mem_filter.mp h
        obtain ⟨hf, hp, hi⟩ := (mem_filter.mp h).2
        have step : ∀ x, f x ∈ U ↔ x ∈ U \ T := fun x => by
          rw [← e]
          by_cases h : x ∈ U <;> simp [h, hf]
        refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, mem_filter.mpr
          ⟨mem_univ _, fun x hx => ?_, fun x hx => ?_,
            fun x => (shorten f hf step k x).not.mp (hi x)⟩⟩
        · by_cases h : x ∈ T
          · simp [h]
            rw [← e, mem_filter] at h
            exact (mem_union.mp (hp x h.1)).resolve_left h.2
          · simp [h]
        · by_cases h : x ∈ T <;> simp [h]
          exact hf x fun a => hx (mem_sdiff.mpr ⟨a, h⟩)
        · rw [Finset.mem_sdiff] at hx
          simp [sdiff_union_of_subset hT, step, hx]
      · rw [Prod.ext_iff] at h
        ext x
        by_cases hx : x ∈ T
        · simpa [hx] using congr_fun h.1 x
        · simpa [hx] using congr_fun h.2 x
      · obtain ⟨hp, h⟩ := mem_product.mp h
        obtain ⟨hf, hg, hi⟩ := (mem_filter.mp h).2
        rw [Fintype.mem_piFinset] at hp
        have hA : ∀ x ∈ T, z.1 x ∈ A := fun x h => by simpa [h] using hp x
        have hf' : ∀ x ∉ U, T.piecewise z.1 z.2 x = x := fun x hx => by
          simp [mt (@hT x) hx, hf x (by simp [hx])]
        have step : ∀ x, T.piecewise z.1 z.2 x ∈ U ↔ x ∈ U \ T := fun x => by
          by_cases h : x ∈ T
          · simp [h, disjoint_right.mp ha (hA x h)]
          by_cases hu : x ∈ U
          · have := hg x (by simp [h, hu])
            rw [sdiff_union_of_subset hT] at this
            simp [h, hu, this]
          · simp [hf' x hu, hu]
        have e : T.piecewise id (T.piecewise z.1 z.2) = z.2 := by
          ext x
          by_cases h : x ∈ T <;> simp [h, hf]
        refine ⟨T.piecewise z.1 z.2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf',
          fun x hx => ?_, fun x => ?_⟩, ?_⟩, Prod.ext (funext fun x => ?_) e⟩
        · by_cases h : x ∈ T
          · simp [h, hA x h]
          · exact mem_union_left _ ((step x).mpr (mem_sdiff.mpr ⟨hx, h⟩))
        · rw [shorten _ hf' step, e]
          exact hi x
        · ext x
          simp only [mem_filter, step, Finset.mem_sdiff]
          exact ⟨fun ⟨hxU, h⟩ => by by_contra hxT; exact h ⟨hxU, hxT⟩,
            fun hxT => ⟨hT hxT, fun ⟨_, hn⟩ => hn hxT⟩⟩
        · by_cases h : x ∈ T
          · simp [h]
          · have := hp x
            simp [h] at this ⊢
            exact this.symm
    · rw [sum_powerset_apply_card fun j => A.card ^ j * layers k (U.card - j) j]
      simp [mul_assoc]

lemma g_eq_layers (n k : ℕ) : g n k = n * layers k (n - 1) 1 := by
  unfold g
  rw [Nat.subtype_card (univ.biUnion fun r => Forest k {r}ᶜ {r}) fun f => ?_, card_biUnion]
  · simp [forest_card, card_compl]
  · exact fun r _ s _ h => disjoint_left.mpr fun f a b => h <| by
      simp [Forest] at a b
      rw [← a.2 r, b.2 r]
  · rw [Set.encard_eq_one, mem_biUnion]
    refine exists_congr fun r => ?_
    have := Nonempty.intro r
    simp [Forest, Set.range_eq_singleton_iff]
    exact fun h => by simpa [h] using Function.Commute.self_iterate f k r

end LayerCount

section ExactValuesAndMono

lemma layers_zero_left (k a : ℕ) : layers k 0 a = 1 := by
  induction k generalizing a with
  | zero => simp [layers]
  | succ k ih => simp [layers, ih]

lemma layers_zero_right (k m : ℕ) (hm : 1 ≤ m) : layers k m 0 = 0 := by
  induction k with
  | zero => simp [layers, Nat.ne_of_gt hm]
  | succ k ih =>
    simp only [layers]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [ih]
    · simp [zero_pow hj]

lemma layers_one (m a : ℕ) : layers 1 m a = a ^ m := by
  simp only [layers]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j hj hjm
    have hlt : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
    have hne : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [hne]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

lemma g_one (n : ℕ) : g n 1 = n := by
  rw [g_eq_layers, layers_one, one_pow, mul_one]

lemma layers_cayley (m : ℕ) :
    ∀ k a : ℕ, 1 ≤ m → m ≤ k → layers k m a = a * (a + m) ^ (m - 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k a hm hmk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [layers, Finset.sum_range_succ']
    have h0 : layers k' m 0 = 0 := layers_zero_right k' m hm
    simp only [Nat.sub_zero, h0, mul_zero, add_zero]
    have hterm : ∀ i ∈ Finset.range m,
        m.choose (i + 1) * a ^ (i + 1) * layers k' (m - (i + 1)) (i + 1) =
          a * (a ^ i * m ^ (m - 1 - i) * (m - 1).choose i) := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      by_cases hlast : i + 1 = m
      · have hsub : m - (i + 1) = 0 := by omega
        have hsub2 : m - 1 - i = 0 := by omega
        have hch : (m - 1).choose i = 1 := by
          have : m - 1 = i := by omega
          rw [this, Nat.choose_self]
        rw [hsub, layers_zero_left, hlast, Nat.choose_self, hsub2, hch]
        rw [← hlast, pow_succ']
        ring
      · have hlt : i + 1 < m := lt_of_le_of_ne him hlast
        have hpos : 1 ≤ m - (i + 1) := by omega
        have hltm : m - (i + 1) < m := by omega
        have hle : m - (i + 1) ≤ k' := by omega
        rw [ih (m - (i + 1)) hltm k' (i + 1) hpos hle]
        have hadd : i + 1 + (m - (i + 1)) = m := by omega
        rw [hadd]
        have hch : m.choose (i + 1) * (i + 1) = m * (m - 1).choose i := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ m by omega)
          have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ m - 1 by omega)
          have h3 : m - (i + 1) = m - 1 - i := by omega
          have h4 : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
          have h5 : m.factorial = m * (m - 1).factorial :=
            (Nat.mul_factorial_pred (by omega)).symm
          rw [h3, h4, h5] at h1
          have hfac_pos : 0 < i.factorial * (m - 1 - i).factorial :=
            Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (m - 1 - i))
          have hmul : m.choose (i + 1) * (i + 1) * (i.factorial * (m - 1 - i).factorial) =
              m * (m - 1).choose i * (i.factorial * (m - 1 - i).factorial) := by
            calc
              m.choose (i + 1) * (i + 1) * (i.factorial * (m - 1 - i).factorial)
                  = m.choose (i + 1) * ((i + 1) * i.factorial) * (m - 1 - i).factorial := by ring
              _ = m * (m - 1).factorial := h1
              _ = m * ((m - 1).choose i * i.factorial * (m - 1 - i).factorial) := by rw [← h2]
              _ = m * (m - 1).choose i * (i.factorial * (m - 1 - i).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
        have hexp : m - 1 - i = (m - (i + 1) - 1) + 1 := by omega
        rw [hexp, pow_succ', pow_succ]
        calc
          m.choose (i + 1) * (a * a ^ i) * ((i + 1) * m ^ (m - (i + 1) - 1))
              = a * (a ^ i * m ^ (m - (i + 1) - 1) * (m.choose (i + 1) * (i + 1))) := by ring
          _ = a * (a ^ i * m ^ (m - (i + 1) - 1) * (m * (m - 1).choose i)) := by rw [hch]
          _ = a * (a ^ i * (m ^ (m - (i + 1) - 1) * m) * (m - 1).choose i) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [add_pow a m (m - 1)]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    simp only [Nat.cast_id]

lemma g_pred (n : ℕ) (hn : 2 ≤ n) : g n (n - 1) = n ^ (n - 1) := by
  rw [g_eq_layers, layers_cayley (n - 1) (n - 1) 1 (by omega) le_rfl]
  have h1 : 1 + (n - 1) = n := by omega
  have h2 : n - 1 = (n - 1 - 1) + 1 := by omega
  rw [h1, one_mul]
  conv_rhs => rw [h2]
  rw [pow_succ']

lemma g_mono (n k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) : g n k₁ ≤ g n k₂ := by
  unfold g
  have hsub : ∀ f : Fin n → Fin n,
      (Set.range (f^[k₁])).encard = 1 → (Set.range (f^[k₂])).encard = 1 := by
    intro f hf
    rw [Set.encard_eq_one] at hf ⊢
    rcases hf with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hconst : ∀ x : Fin n, f^[k₁] x = r := fun x => by
      have : f^[k₁] x ∈ ({r} : Set (Fin n)) := hr ▸ ⟨x, rfl⟩
      simpa using this
    have hfix : f r = r := by
      have := hconst (f r)
      rw [← Function.Commute.self_iterate f k₁ r, hconst r] at this
      exact this
    have hiter : ∀ d x, f^[k₁ + d] x = r := by
      intro d x
      induction d with
      | zero => exact hconst x
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
    have hne : Nonempty (Fin n) := ⟨r⟩
    rw [Set.range_eq_singleton_iff]
    intro x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hiter d x
  exact Nat.card_le_card_of_injective
    (fun x => ⟨x.1, hsub x.1 x.2⟩)
    (fun a b hab => Subtype.ext (Subtype.mk.inj hab))

lemma g_pos (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ g n k := by
  calc
    1 ≤ n := hn
    _ = g n 1 := (g_one n).symm
    _ ≤ g n k := g_mono n 1 k hk

lemma h_boundary (n : ℕ) (hn : 2 ≤ n) : h n 1 = 1 ∧ h n (n - 1) = (n : ℝ) - 1 := by
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogpos
  constructor
  · unfold h
    rw [g_one, div_self hlogne]
  · unfold h
    rw [g_pred n hn]
    push_cast
    rw [Real.log_pow, mul_div_cancel_right₀ _ hlogne]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num

lemma h_mono (n k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hk₂ : k₂ < n) :
    h n k₁ ≤ h n k₂ := by
  have hn : 2 ≤ n := by omega
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hg1 : 0 < (g n k₁ : ℝ) := by
    have := g_pos n k₁ (by omega) hk₁
    exact_mod_cast (by omega : 0 < g n k₁)
  have hgle : (g n k₁ : ℝ) ≤ (g n k₂ : ℝ) := by exact_mod_cast g_mono n k₁ k₂ hk
  unfold h
  exact div_le_div_of_nonneg_right (Real.log_le_log hg1 hgle) (le_of_lt hlogpos)

end ExactValuesAndMono

section StirlingBounds

lemma factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.exp 1 * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ihm := ih hm1
      set k : ℕ := m + 1
      have hkpos : (0 : ℝ) < k := by positivity
      have hexp : (((k : ℝ) + 1) / k) ^ k ≤ Real.exp 1 := by
        have h1 : ((k : ℝ) + 1) / k ≤ Real.exp (1 / k) := by
          have : ((k : ℝ) + 1) / k = 1 / k + 1 := by field_simp; ring
          rw [this]
          exact Real.add_one_le_exp (1 / k)
        calc
          (((k : ℝ) + 1) / k) ^ k ≤ (Real.exp (1 / k)) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
          _ = Real.exp ((k : ℝ) * (1 / k)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel (ne_of_gt hkpos)]
      have hstep : Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) ≤
          ((k : ℝ) + 1) * (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) := by
        have hpow : (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) =
            ((k : ℝ) + 1) / Real.exp 1 * ((((k : ℝ) + 1) / k) ^ k * ((k : ℝ) / Real.exp 1) ^ k) := by
          rw [pow_succ', ← mul_pow]
          congr 2
          field_simp
        rw [hpow]
        have hmul : (((k : ℝ) + 1) / k) ^ k * ((k : ℝ) / Real.exp 1) ^ k ≤
            Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        have h2 : Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1 *
            ((((k : ℝ) + 1) / k) ^ k * ((k : ℝ) / Real.exp 1) ^ k)) ≤
            Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1 *
            (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmul (by positivity))
            (le_of_lt (Real.exp_pos 1))
        have hsimp : Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1 *
            (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k)) =
            ((k : ℝ) + 1) * (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) := by
          have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
          field_simp
        linarith
      calc
        Real.exp 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)
            = Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by push_cast; rfl
        _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) := hstep
        _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left ihm (by positivity)
        _ = ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ k]; push_cast; ring

lemma factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ihm := ih hm1
      set k : ℕ := m + 1
      have hkpos : (0 : ℝ) < k := by positivity
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hexp : Real.exp 1 ≤ (((k : ℝ) + 1) / k) ^ (k + 1) := by
        have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
          have : (k : ℝ) / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) + 1 := by field_simp; ring
          rw [this]
          exact Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
        have h2 : ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ (Real.exp 1)⁻¹ := by
          calc
            ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1)
                ≤ (Real.exp (-(1 / ((k : ℝ) + 1)))) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) h1 (k + 1)
            _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-(1 / ((k : ℝ) + 1)))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp (-1) := by
                congr 1; push_cast; field_simp
            _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        have hinv : (((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1))⁻¹ = (((k : ℝ) + 1) / k) ^ (k + 1) := by
          rw [← inv_pow, inv_div]
        rw [← hinv]
        have h3 := inv_anti₀ (by positivity) h2
        simpa using h3
      have hstep : ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) ≤
          Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
        have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
        have hmul : Real.exp 1 * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ (k + 1)) ≤
            (((k : ℝ) + 1) / k) ^ (k + 1) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        have hlhs : Real.exp 1 * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ (k + 1)) =
            (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * (k : ℝ) := by
          rw [pow_succ]; field_simp
        have hrhs : (((k : ℝ) + 1) / k) ^ (k + 1) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ (k + 1)) =
            (k : ℝ) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
          have : (((k : ℝ) + 1) / k) ^ (k + 1) * ((k : ℝ) / Real.exp 1) ^ (k + 1) =
              (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
            rw [← mul_pow]; congr 1; field_simp
          calc
            (((k : ℝ) + 1) / k) ^ (k + 1) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ (k + 1))
                = (k : ℝ) * ((((k : ℝ) + 1) / k) ^ (k + 1) * ((k : ℝ) / Real.exp 1) ^ (k + 1)) := by ring
            _ = (k : ℝ) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by rw [this]
        have hcore : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
            (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
          have h4 : (k : ℝ) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) ≤
              (k : ℝ) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
            linarith
          exact le_of_mul_le_mul_left h4 hkpos
        have h5 := mul_le_mul_of_nonneg_left hcore
          (show 0 ≤ Real.exp 1 * ((k : ℝ) + 1) by positivity)
        linarith
      calc
        ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ k]; push_cast; ring
        _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ihm (by positivity)
        _ ≤ Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := hstep
        _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          push_cast; rfl

lemma log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) := by
  have hpos : 0 < Real.exp 1 * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have h1 := Real.log_le_log hpos (factorial_lower n hn)
  rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity),
    Real.log_exp, Real.log_pow,
    Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h1
  linarith

lemma log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 := by
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 := Real.log_le_log hpos (factorial_upper n hn)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity),
    Real.log_exp, Real.log_pow,
    Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h1
  linarith

end StirlingBounds

section IterLogHelpers

noncomputable def L (j : ℕ) (x : ℝ) : ℝ := (Real.log^[j]) x

lemma L_zero (x : ℝ) : L 0 x = x := rfl

lemma L_succ (j : ℕ) (x : ℝ) : L (j + 1) x = Real.log (L j x) :=
  Function.iterate_succ_apply' Real.log j x

lemma tendsto_L (j : ℕ) : Tendsto (fun n : ℕ => L j (n : ℝ)) atTop atTop := by
  induction j with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ j ih =>
    simp_rw [L_succ]
    exact Real.tendsto_log_atTop.comp ih

lemma eventually_L_ge (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ k, C ≤ L m (n : ℝ) := by
  have h : ∀ m ∈ Finset.range (k + 1), ∀ᶠ n : ℕ in atTop, C ≤ L m (n : ℝ) := fun m _ =>
    (tendsto_L m).eventually_ge_atTop C
  filter_upwards [(Finset.eventually_all (Finset.range (k + 1))).mpr h] with n hn m hm
  exact hn m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

lemma L_antitone {x : ℝ} {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂)
    (hpos : ∀ m ≤ j₂, 1 ≤ L m x) : L j₂ x ≤ L j₁ x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (fun m hm => hpos m (by omega))
    rw [← Nat.add_assoc, L_succ]
    have h1 : 0 < L (j₁ + d) x := lt_of_lt_of_le zero_lt_one (hpos (j₁ + d) (by omega))
    have h2 : Real.log (L (j₁ + d) x) ≤ L (j₁ + d) x - 1 := Real.log_le_sub_one_of_pos h1
    linarith

lemma log_le_half_sqrt {x : ℝ} (hx : 4096 ≤ x) :
    Real.log x ≤ (1 / 2) * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  set u := Real.sqrt (Real.sqrt x)
  have husq : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : u ^ 4 = x := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [husq]
      _ = x := Real.sq_sqrt (le_of_lt hxpos)
  have hu8 : 8 ≤ u := by
    have hs1 : 64 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hxpos)]
      linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)]
    linarith
  have hupos : 0 < u := by linarith
  have hlog : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  rw [hlog, ← husq]
  nlinarith

lemma log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← hsq, Real.log_pow]; norm_num
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hspos
  linarith

lemma tendsto_inv_sqrt_comp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => 1 / Real.sqrt (f n)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
    exact le_trans (le_max_left b 0) ((Real.le_sqrt (le_max_right b 0) (by nlinarith)).mpr hx)
  exact tendsto_const_nhds.div_atTop (hsqrt.comp hf)

lemma tendsto_log_div_self_comp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => Real.log (f n) / f n) atTop (nhds 0) := by
  have hupper : Tendsto (fun n => 2 * (1 / Real.sqrt (f n))) atTop (nhds 0) := by
    simpa using (tendsto_inv_sqrt_comp hf).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hf.eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg hn) (by linarith)
  · filter_upwards [hf.eventually_ge_atTop 1] with n hn
    have hpos : 0 < f n := by linarith
    have hspos : 0 < Real.sqrt (f n) := Real.sqrt_pos.mpr hpos
    have h1 := log_le_two_sqrt hn
    calc
      Real.log (f n) / f n ≤ (2 * Real.sqrt (f n)) / f n :=
        div_le_div_of_nonneg_right h1 (le_of_lt hpos)
      _ = 2 * (1 / Real.sqrt (f n)) := by
        have hsq : Real.sqrt (f n) * Real.sqrt (f n) = f n := Real.mul_self_sqrt (le_of_lt hpos)
        field_simp
        linarith

lemma tendsto_log_div_sqrt :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
    have hle : max b 0 ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    exact le_trans (le_max_left b 0) ((Real.le_sqrt (le_max_right b 0) (by positivity)).mpr hle)
  have h2 := (tendsto_log_div_self_comp hsqrt).const_mul 2
  simp only [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hpos)
  have hlog : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    rw [← hsq, Real.log_pow]; norm_num
  rw [hlog, mul_div_assoc]

lemma tendsto_log_pow_div_self (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ)) atTop (nhds 0) := by
  cases k with
  | zero =>
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [pow_zero] using h
  | succ k =>
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity)
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)))
        atTop (nhds 0) := h1.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1))
        atTop (nhds 0) := by
      simpa [zero_pow (Nat.succ_ne_zero k)] using h2.pow (k + 1)
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) (k + 1),
      ← Real.rpow_mul (le_of_lt hpos)]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hne, Real.rpow_one]

end IterLogHelpers

section UpperBound

noncomputable def S : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, r => r * Real.exp (S k r)

lemma S_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ S k r := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact mul_nonneg hr (le_of_lt (Real.exp_pos _))

lemma sum_layers_le_exp (k : ℕ) :
    ∀ (M a : ℕ) {r : ℝ}, 0 ≤ r →
      ∑ m ∈ Finset.range (M + 1),
        (layers k m a : ℝ) / (m.factorial : ℝ) * r ^ m ≤ Real.exp ((a : ℝ) * S k r) := by
  induction k with
  | zero =>
    intro M a r _
    rw [S, mul_zero, Real.exp_zero, Finset.sum_eq_single 0]
    · simp [layers]
    · intro m _ hm
      simp [layers, hm]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h0
  | succ k ih =>
    intro M a r hr
    have hrewrite :
        ∑ m ∈ Finset.range (M + 1),
          (layers (k + 1) m a : ℝ) / (m.factorial : ℝ) * r ^ m =
        ∑ j ∈ Finset.range (M + 1),
          ((a : ℝ) * r) ^ j / (j.factorial : ℝ) *
            ∑ t ∈ Finset.range (M - j + 1),
              (layers k t j : ℝ) / (t.factorial : ℝ) * r ^ t := by
      have h1 : ∀ m ∈ Finset.range (M + 1),
          (layers (k + 1) m a : ℝ) / (m.factorial : ℝ) * r ^ m =
            ∑ j ∈ Finset.range (m + 1),
              ((a : ℝ) * r) ^ j / (j.factorial : ℝ) *
                ((layers k (m - j) j : ℝ) / ((m - j).factorial : ℝ) * r ^ (m - j)) := by
        intro m _
        simp only [layers, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
            (m.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
        have hmpos : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        have hjpos : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hmjpos : ((m - j).factorial : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (m - j)
        have hrpow : r ^ m = r ^ j * r ^ (m - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjm]
        push_cast
        rw [hrpow, mul_pow]
        field_simp
        rw [← hch]
        ring
      rw [Finset.sum_congr rfl h1]
      trans ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if j ≤ m then
            ((a : ℝ) * r) ^ j / (j.factorial : ℝ) *
              ((layers k (m - j) j : ℝ) / ((m - j).factorial : ℝ) * r ^ (m - j))
          else 0
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
          omega
        · intro t ht
          simp only [Finset.mem_range] at ht
          refine ⟨t + j, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · intro m _
          rfl
    rw [hrewrite]
    calc
      ∑ j ∈ Finset.range (M + 1),
          ((a : ℝ) * r) ^ j / (j.factorial : ℝ) *
            ∑ t ∈ Finset.range (M - j + 1),
              (layers k t j : ℝ) / (t.factorial : ℝ) * r ^ t
        ≤ ∑ j ∈ Finset.range (M + 1),
            ((a : ℝ) * r) ^ j / (j.factorial : ℝ) * Real.exp ((j : ℝ) * S k r) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (ih (M - j) j hr) (by positivity)
      _ = ∑ j ∈ Finset.range (M + 1),
            ((a : ℝ) * S (k + 1) r) ^ j / (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [S, Real.exp_nat_mul]
          have : ((a : ℝ) * (r * Real.exp (S k r))) ^ j =
              ((a : ℝ) * r) ^ j * (Real.exp (S k r)) ^ j := by
            rw [← mul_assoc, mul_pow]
          rw [this, mul_div_right_comm]
      _ ≤ Real.exp ((a : ℝ) * S (k + 1) r) :=
          Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg a) (S_nonneg (k + 1) hr)) (M + 1)

lemma log_g_le_saddle (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    Real.log (g n k : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 +
        S k r - ((n : ℝ) - 1) * Real.log r := by
  have hterm : (layers k (n - 1) 1 : ℝ) / ((n - 1).factorial : ℝ) * r ^ (n - 1) ≤
      Real.exp (S k r) := by
    have hsum := sum_layers_le_exp k (n - 1) 1 (le_of_lt hr)
    simp only [Nat.cast_one, one_mul] at hsum
    have hmem : n - 1 ∈ Finset.range (n - 1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hnonneg : ∀ m ∈ Finset.range (n - 1 + 1),
        0 ≤ (layers k m 1 : ℝ) / (m.factorial : ℝ) * r ^ m := fun m _ => by positivity
    exact le_trans (Finset.single_le_sum hnonneg hmem) hsum
  have hg_bound : (g n k : ℝ) * r ^ (n - 1) ≤ (n.factorial : ℝ) * Real.exp (S k r) := by
    have hfact : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      have : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
      exact_mod_cast this
    have hfpos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n - 1)
    have h1 : (layers k (n - 1) 1 : ℝ) * r ^ (n - 1) ≤
        ((n - 1).factorial : ℝ) * Real.exp (S k r) := by
      have := mul_le_mul_of_nonneg_left hterm (le_of_lt hfpos)
      have hsimp : ((n - 1).factorial : ℝ) *
          ((layers k (n - 1) 1 : ℝ) / ((n - 1).factorial : ℝ) * r ^ (n - 1)) =
          (layers k (n - 1) 1 : ℝ) * r ^ (n - 1) := by field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ n by positivity)
    rw [g_eq_layers]
    push_cast
    calc
      (n : ℝ) * (layers k (n - 1) 1 : ℝ) * r ^ (n - 1)
          = (n : ℝ) * ((layers k (n - 1) 1 : ℝ) * r ^ (n - 1)) := by ring
      _ ≤ (n : ℝ) * (((n - 1).factorial : ℝ) * Real.exp (S k r)) := h2
      _ = ((n : ℝ) * ((n - 1).factorial : ℝ)) * Real.exp (S k r) := by ring
      _ = (n.factorial : ℝ) * Real.exp (S k r) := by rw [hfact]
  have hgpos : (0 : ℝ) < (g n k : ℝ) := by
    have := g_pos n k (by omega) hk
    exact_mod_cast (by omega : 0 < g n k)
  have hlog := Real.log_le_log (mul_pos hgpos (pow_pos hr (n - 1))) hg_bound
  rw [Real.log_mul (ne_of_gt hgpos) (ne_of_gt (pow_pos hr (n - 1))), Real.log_pow,
    Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero n) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp] at hlog
  have hst := log_factorial_upper n (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [hsub] at hlog
  linarith

lemma S_two_le (k : ℕ) (hk : 2 ≤ k) {n : ℕ}
    (hL : ∀ m ≤ k, 4096 ≤ L m (n : ℝ)) :
    let r := L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)
    0 < r ∧ r ≤ L (k - 1) (n : ℝ) ∧ S 2 r ≤ L (k - 2) (n : ℝ) / L (k - 1) (n : ℝ) := by
  intro r
  have hLk1 : 4096 ≤ L (k - 1) (n : ℝ) := hL (k - 1) (by omega)
  have hLk : 4096 ≤ L k (n : ℝ) := hL k le_rfl
  have hLk2 : 4096 ≤ L (k - 2) (n : ℝ) := hL (k - 2) (by omega)
  have hL_eq : L k (n : ℝ) = Real.log (L (k - 1) (n : ℝ)) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, L_succ]
  have hL_eq2 : L (k - 1) (n : ℝ) = Real.log (L (k - 2) (n : ℝ)) := by
    have : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [this, L_succ]
  have hsmall : L k (n : ℝ) ≤ (1 / 2) * Real.sqrt (L (k - 1) (n : ℝ)) := by
    rw [hL_eq]; exact log_le_half_sqrt hLk1
  have hsqrt_le : Real.sqrt (L (k - 1) (n : ℝ)) ≤ L (k - 1) (n : ℝ) / 4 := by
    have hpos : 0 < L (k - 1) (n : ℝ) := by linarith
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have hrpos : 0 < r := by
    show 0 < L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)
    linarith
  have hrle : r ≤ L (k - 1) (n : ℝ) := by
    show L (k - 1) (n : ℝ) - 2 * L k (n : ℝ) ≤ L (k - 1) (n : ℝ)
    linarith
  refine ⟨hrpos, hrle, ?_⟩
  have hS2 : S 2 r = r * Real.exp r := by simp [S]
  rw [hS2]
  have hexp : Real.exp r = L (k - 2) (n : ℝ) / (L (k - 1) (n : ℝ)) ^ 2 := by
    have hE1 : Real.exp (L (k - 1) (n : ℝ)) = L (k - 2) (n : ℝ) := by
      rw [hL_eq2, Real.exp_log (by linarith : 0 < L (k - 2) (n : ℝ))]
    have hE2 : Real.exp (2 * L k (n : ℝ)) = (L (k - 1) (n : ℝ)) ^ 2 := by
      rw [hL_eq, show (2 : ℝ) * Real.log (L (k - 1) (n : ℝ)) =
        ((2 : ℕ) : ℝ) * Real.log (L (k - 1) (n : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith : 0 < L (k - 1) (n : ℝ))]
    show Real.exp (L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)) = _
    rw [Real.exp_sub, hE1, hE2]
  rw [hexp]
  have hmul : r * (L (k - 2) (n : ℝ) / (L (k - 1) (n : ℝ)) ^ 2) ≤
      L (k - 1) (n : ℝ) * (L (k - 2) (n : ℝ) / (L (k - 1) (n : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_right hrle (by positivity)
  have hsimp : L (k - 1) (n : ℝ) * (L (k - 2) (n : ℝ) / (L (k - 1) (n : ℝ)) ^ 2) =
      L (k - 2) (n : ℝ) / L (k - 1) (n : ℝ) := by
    have hne : L (k - 1) (n : ℝ) ≠ 0 := by linarith
    field_simp
  linarith

lemma S_iter_le (k : ℕ) (hk : 3 ≤ k) {n : ℕ}
    (hL : ∀ m ≤ k, 4096 ≤ L m (n : ℝ)) :
    let r := L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)
    S k r ≤ Real.log (n : ℝ) * Real.sqrt (n : ℝ) := by
  intro r
  obtain ⟨hrpos, hrle, hS2⟩ := S_two_le k (by omega) hL
  have hL1 : ∀ m ≤ k, 1 ≤ L m (n : ℝ) := fun m hm => le_trans (by norm_num) (hL m hm)
  have hmid : ∀ j : ℕ, 2 ≤ j → j ≤ k - 1 → S j r ≤ (1 / 2) * L (k - j) (n : ℝ) := by
    intro j hj2
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjk
      by_cases hbase : j = 1
      · subst hbase
        have hLk1 : 2 ≤ L (k - 1) (n : ℝ) := le_trans (by norm_num) (hL (k - 1) (by omega))
        have hLk2 : 0 ≤ L (k - 2) (n : ℝ) := le_trans (by norm_num) (hL (k - 2) (by omega))
        calc
          S 2 r ≤ L (k - 2) (n : ℝ) / L (k - 1) (n : ℝ) := hS2
          _ ≤ L (k - 2) (n : ℝ) / 2 :=
            div_le_div_of_nonneg_left hLk2 (by norm_num) hLk1
          _ = (1 / 2) * L (k - 2) (n : ℝ) := by ring
      · have hj2' : 2 ≤ j := by omega
        have hih := ih hj2' (by omega)
        rw [S]
        have hm_le : k - (j + 1) ≤ k := by omega
        have hLm : 4096 ≤ L (k - (j + 1)) (n : ℝ) := hL (k - (j + 1)) hm_le
        have hLsucc : L (k - j) (n : ℝ) = Real.log (L (k - (j + 1)) (n : ℝ)) := by
          have : k - j = (k - (j + 1)) + 1 := by omega
          conv_lhs => rw [this, L_succ]
        have hexp : Real.exp (S j r) ≤ Real.sqrt (L (k - (j + 1)) (n : ℝ)) := by
          calc
            Real.exp (S j r) ≤ Real.exp ((1 / 2) * L (k - j) (n : ℝ)) :=
              Real.exp_le_exp.mpr hih
            _ = Real.exp (Real.log (L (k - (j + 1)) (n : ℝ)) / 2) := by
              rw [hLsucc]; ring_nf
            _ = Real.sqrt (L (k - (j + 1)) (n : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < L (k - (j + 1)) (n : ℝ))]
              ring_nf
        have hLk1_le : L (k - 1) (n : ℝ) ≤ (1 / 2) * Real.sqrt (L (k - (j + 1)) (n : ℝ)) := by
          have hanti : L (k - 1) (n : ℝ) ≤ L (k - j) (n : ℝ) :=
            L_antitone (by omega) (fun m hm => hL1 m (by omega))
          rw [hLsucc] at hanti
          exact le_trans hanti (log_le_half_sqrt hLm)
        calc
          r * Real.exp (S j r) ≤ L (k - 1) (n : ℝ) * Real.sqrt (L (k - (j + 1)) (n : ℝ)) :=
            mul_le_mul hrle hexp (le_of_lt (Real.exp_pos _)) (by linarith)
          _ ≤ ((1 / 2) * Real.sqrt (L (k - (j + 1)) (n : ℝ))) *
              Real.sqrt (L (k - (j + 1)) (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hLk1_le (Real.sqrt_nonneg _)
          _ = (1 / 2) * (Real.sqrt (L (k - (j + 1)) (n : ℝ)) *
              Real.sqrt (L (k - (j + 1)) (n : ℝ))) := by ring
          _ = (1 / 2) * L (k - (j + 1)) (n : ℝ) := by
            rw [Real.mul_self_sqrt (by linarith)]
  have hprev := hmid (k - 1) (by omega) le_rfl
  have hk_eq : k = (k - 1) + 1 := by omega
  have hsub1 : k - (k - 1) = 1 := by omega
  rw [hsub1] at hprev
  conv_lhs => rw [hk_eq, S]
  have hnpos : 0 < (n : ℝ) := by
    have := hL 0 (by omega); rw [L_zero] at this; linarith
  have hexp : Real.exp (S (k - 1) r) ≤ Real.sqrt (n : ℝ) := by
    calc
      Real.exp (S (k - 1) r) ≤ Real.exp ((1 / 2) * L 1 (n : ℝ)) :=
        Real.exp_le_exp.mpr hprev
      _ = Real.exp (Real.log (n : ℝ) / 2) := by
        rw [L_succ, L_zero]; ring_nf
      _ = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]; ring_nf
  have hrlog : r ≤ Real.log (n : ℝ) := by
    have hanti : L (k - 1) (n : ℝ) ≤ L 1 (n : ℝ) :=
      L_antitone (by omega) (fun m hm => hL1 m (by omega))
    rw [L_succ, L_zero] at hanti
    exact le_trans hrle hanti
  exact mul_le_mul hrlog hexp (le_of_lt (Real.exp_pos _)) (Real.log_nonneg (by
    have := hL 0 (by omega); rw [L_zero] at this; linarith))

lemma eventually_lower_deficit (k : ℕ) (hk : 2 ≤ k) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        1 - ε ≤ ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) - L k (n : ℝ) := by
  intro ε hε
  -- Error terms all tend to 0
  have h_log_div_n : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) atTop (nhds (0 + 0)) :=
      (tendsto_log_div_self_comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simp only [add_zero] at h1
    refine h1.congr fun n => by rw [add_div]
  have h_S_div_n : Tendsto
      (fun n : ℕ => S k (L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    by_cases hk2 : k = 2
    · subst hk2
      have hupper : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [eventually_L_ge 2 4096] with n hL
        obtain ⟨hrpos, _, _⟩ := S_two_le 2 le_rfl hL
        exact div_nonneg (S_nonneg 2 (le_of_lt hrpos)) (Nat.cast_nonneg n)
      · filter_upwards [eventually_L_ge 2 4096] with n hL
        obtain ⟨_, _, hS2⟩ := S_two_le 2 le_rfl hL
        have hnpos : 0 < (n : ℝ) := by
          have := hL 0 (by omega); rw [L_zero] at this; linarith
        have hS2' : S 2 (L 1 (n : ℝ) - 2 * L 2 (n : ℝ)) ≤ (n : ℝ) / Real.log (n : ℝ) := by
          simpa [L_zero, L_succ] using hS2
        calc
          S 2 (L 1 (n : ℝ) - 2 * L 2 (n : ℝ)) / (n : ℝ)
              ≤ ((n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hS2' (le_of_lt hnpos)
          _ = 1 / Real.log (n : ℝ) := by
            rw [div_div, mul_comm, ← div_div, div_self (ne_of_gt hnpos)]
    · have hk3 : 3 ≤ k := by omega
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_log_div_sqrt ?_ ?_
      · filter_upwards [eventually_L_ge k 4096] with n hL
        obtain ⟨hrpos, _, _⟩ := S_two_le k hk hL
        exact div_nonneg (S_nonneg k (le_of_lt hrpos)) (Nat.cast_nonneg n)
      · filter_upwards [eventually_L_ge k 4096] with n hL
        have hSk := S_iter_le k hk3 hL
        have hnpos : 0 < (n : ℝ) := by
          have := hL 0 (by omega); rw [L_zero] at this; linarith
        calc
          S k (L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)) / (n : ℝ)
              ≤ (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hSk (le_of_lt hnpos)
          _ = Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
            have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnpos)
            field_simp
            rw [Real.sq_sqrt (le_of_lt hnpos)]
  have h_ratio : Tendsto (fun n : ℕ => 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_log_div_self_comp (tendsto_L (k - 1))).const_mul 2
    simp only [mul_zero] at h0
    refine h0.congr fun n => ?_
    have hk_eq : k = (k - 1) + 1 := by omega
    have hLk : L k (n : ℝ) = Real.log (L (k - 1) (n : ℝ)) := by
      conv_lhs => rw [hk_eq, L_succ]
    rw [hLk]
    ring
  have h_log_corr : Tendsto
      (fun n : ℕ => Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h_ratio
    have h2 : Tendsto (fun n : ℕ => Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)))
        atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    simpa [Real.log_one] using h2
  have h_Lk_div_n : Tendsto (fun n : ℕ => L k (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_log_div_self_comp tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_L_ge k 1] with n hL
      exact div_nonneg (by linarith [hL k le_rfl]) (Nat.cast_nonneg n)
    · filter_upwards [eventually_L_ge k 1] with n hL
      have hanti : L k (n : ℝ) ≤ L 1 (n : ℝ) := L_antitone (by omega) hL
      rw [L_succ, L_zero] at hanti
      exact div_le_div_of_nonneg_right hanti (Nat.cast_nonneg n)
  have h_comb : Tendsto (fun n : ℕ =>
      1 - (Real.log (n : ℝ) + 1) / (n : ℝ)
        - S k (L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)) / (n : ℝ)
        + Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ))
        - L k (n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub h_log_div_n).sub h_S_div_n).add
      h_log_corr).sub h_Lk_div_n
    simpa using h
  filter_upwards [eventually_L_ge k 4096, Filter.eventually_ge_atTop (max 2 (k + 1)),
    h_comb.eventually (Ici_mem_nhds (show 1 - ε < 1 by linarith))] with n hL hn hval
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨hrpos, hrle, _⟩ := S_two_le k hk hL
  set r := L (k - 1) (n : ℝ) - 2 * L k (n : ℝ)
  have hLk1pos : 0 < L (k - 1) (n : ℝ) := by linarith [hL (k - 1) (by omega)]
  have hr_eq : r = L (k - 1) (n : ℝ) * (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) := by
    have hne : L (k - 1) (n : ℝ) ≠ 0 := ne_of_gt hLk1pos
    show L (k - 1) (n : ℝ) - 2 * L k (n : ℝ) = _
    field_simp
  have h1mpos : 0 < 1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ) := by
    have : 0 < L (k - 1) (n : ℝ) * (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) := hr_eq ▸ hrpos
    exact pos_of_mul_pos_right this (le_of_lt hLk1pos)
  have hlogr : Real.log r = L k (n : ℝ) + Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hLk : L k (n : ℝ) = Real.log (L (k - 1) (n : ℝ)) := by
      conv_lhs => rw [hk_eq, L_succ]
    rw [hr_eq, Real.log_mul (ne_of_gt hLk1pos) (ne_of_gt h1mpos), hLk]
  have hlogr_le : Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) ≤ 0 := by
    refine Real.log_nonpos (le_of_lt h1mpos) ?_
    have hLkpos : 0 ≤ L k (n : ℝ) := by linarith [hL k le_rfl]
    have : 0 ≤ 2 * L k (n : ℝ) / L (k - 1) (n : ℝ) := by positivity
    linarith
  have hsaddle := log_g_le_saddle n k hn2 (by omega) hrpos
  have hsimp_h : ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) =
      Real.log (n : ℝ) - Real.log (g n k : ℝ) / (n : ℝ) := by
    unfold h
    have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogpos
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp
  rw [hsimp_h]
  have hdiv : Real.log (g n k : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - 1 + (Real.log (n : ℝ) + 1) / (n : ℝ) + S k r / (n : ℝ) -
        ((n : ℝ) - 1) / (n : ℝ) * Real.log r := by
    have h1 := div_le_div_of_nonneg_right hsaddle (le_of_lt hnpos)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hrhs : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 +
          S k r - ((n : ℝ) - 1) * Real.log r) / (n : ℝ) =
        Real.log (n : ℝ) - 1 + (Real.log (n : ℝ) + 1) / (n : ℝ) + S k r / (n : ℝ) -
          ((n : ℝ) - 1) / (n : ℝ) * Real.log r := by
      field_simp
      ring
    linarith
  have hcorr_bound :
      ((n : ℝ) - 1) / (n : ℝ) * Real.log r - L k (n : ℝ) ≥
        Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) - L k (n : ℝ) / (n : ℝ) := by
    rw [hlogr]
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have h1 : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by field_simp
    rw [h1]
    have h2 : 0 ≤ -(1 / (n : ℝ)) * Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) := by
      nlinarith [div_nonneg zero_le_one (le_of_lt hnpos)]
    have hexp : (1 - 1 / (n : ℝ)) *
          (L k (n : ℝ) + Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ))) - L k (n : ℝ) =
        Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ)) - L k (n : ℝ) / (n : ℝ) +
          (-(1 / (n : ℝ)) * Real.log (1 - 2 * L k (n : ℝ) / L (k - 1) (n : ℝ))) := by
      ring
    linarith
  linarith

end UpperBound

section LowerBound

def pathWeight : ℕ → List ℕ → ℕ
  | _, [] => 1
  | a, m :: rest => (m + rest.sum).choose m * a ^ m * pathWeight m rest

lemma pathWeight_le_layers (a : ℕ) (ms : List ℕ) :
    pathWeight a ms ≤ layers ms.length ms.sum a := by
  induction ms generalizing a with
  | nil => simp [pathWeight, layers]
  | cons m rest ih =>
    simp only [pathWeight, List.length_cons, List.sum_cons, layers]
    have hmem : m ∈ Finset.range (m + rest.sum + 1) := Finset.mem_range.mpr (by omega)
    have h1 : (m + rest.sum).choose m * a ^ m * layers rest.length (m + rest.sum - m) m ≤
        ∑ j ∈ Finset.range (m + rest.sum + 1),
          (m + rest.sum).choose j * a ^ j * layers rest.length (m + rest.sum - j) j :=
      Finset.single_le_sum
        (f := fun j => (m + rest.sum).choose j * a ^ j * layers rest.length (m + rest.sum - j) j)
        (fun _ _ => Nat.zero_le _) hmem
    rw [Nat.add_sub_cancel_left] at h1
    exact le_trans (Nat.mul_le_mul_left _ (ih m)) h1

lemma pathWeight_pos (a : ℕ) (ha : 1 ≤ a) (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) :
    1 ≤ pathWeight a ms := by
  induction ms generalizing a with
  | nil => simp [pathWeight]
  | cons m rest ih =>
    simp only [pathWeight]
    have hm1 : 1 ≤ m := hms m (by simp)
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hms x (by simp [hx])
    have h1 : 1 ≤ (m + rest.sum).choose m := Nat.choose_pos (by omega)
    have h2 : 1 ≤ a ^ m := Nat.one_le_pow m a (by omega)
    have h3 : 1 ≤ pathWeight m rest := ih m hm1 hrest
    calc
      1 = 1 * 1 * 1 := by norm_num
      _ ≤ (m + rest.sum).choose m * a ^ m * pathWeight m rest :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

noncomputable def logBound : ℝ → List ℕ → ℝ
  | _, [] => 0
  | a, m :: rest =>
      (m : ℝ) * Real.log ((m : ℝ) / a) + Real.log (m : ℝ) + 1 + logBound (m : ℝ) rest

lemma log_sub_log_pathWeight_le (a : ℕ) (ha : 1 ≤ a) (ms : List ℕ)
    (hms : ∀ m ∈ ms, 1 ≤ m) :
    Real.log (ms.sum.factorial : ℝ) - Real.log (pathWeight a ms : ℝ) ≤
      logBound (a : ℝ) ms - (ms.sum : ℝ) := by
  induction ms generalizing a with
  | nil =>
    simp [pathWeight, logBound]
  | cons m rest ih =>
    have hm1 : 1 ≤ m := hms m (by simp)
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hms x (by simp [hx])
    have hih := ih m hm1 hrest
    simp only [List.sum_cons, pathWeight, logBound, Nat.cast_add]
    have hpw_pos : (0 : ℝ) < (pathWeight m rest : ℝ) := by
      have := pathWeight_pos m hm1 rest hrest
      exact_mod_cast (by omega : 0 < pathWeight m rest)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hch_pos : (0 : ℝ) < ((m + rest.sum).choose m : ℝ) := by
      have := Nat.choose_pos (show m ≤ m + rest.sum by omega)
      exact_mod_cast (by omega : 0 < (m + rest.sum).choose m)
    have hch : ((m + rest.sum).choose m : ℝ) * (m.factorial : ℝ) * (rest.sum.factorial : ℝ) =
        ((m + rest.sum).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + rest.sum by omega)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hlog_fact : Real.log ((m + rest.sum).factorial : ℝ) =
        Real.log ((m + rest.sum).choose m : ℝ) + Real.log (m.factorial : ℝ) +
          Real.log (rest.sum.factorial : ℝ) := by
      rw [← hch,
        Real.log_mul (mul_ne_zero (ne_of_gt hch_pos) (by exact_mod_cast Nat.factorial_ne_zero m))
          (by exact_mod_cast Nat.factorial_ne_zero rest.sum),
        Real.log_mul (ne_of_gt hch_pos) (by exact_mod_cast Nat.factorial_ne_zero m)]
    have hlog_pw : Real.log (((m + rest.sum).choose m * a ^ m * pathWeight m rest : ℕ) : ℝ) =
        Real.log ((m + rest.sum).choose m : ℝ) + (m : ℝ) * Real.log (a : ℝ) +
          Real.log (pathWeight m rest : ℝ) := by
      push_cast
      rw [Real.log_mul (mul_ne_zero (ne_of_gt hch_pos) (ne_of_gt (pow_pos ha_pos m)))
          (ne_of_gt hpw_pos),
        Real.log_mul (ne_of_gt hch_pos) (ne_of_gt (pow_pos ha_pos m)),
        Real.log_pow]
    have hst := log_factorial_upper m hm1
    have hdiv : Real.log ((m : ℝ) / (a : ℝ)) = Real.log (m : ℝ) - Real.log (a : ℝ) :=
      Real.log_div (ne_of_gt hm_pos) (ne_of_gt ha_pos)
    rw [hlog_fact, hlog_pw, hdiv]
    linarith

lemma logBound_append (a : ℝ) (l : List ℕ) (hl : l ≠ []) (mk : ℕ) :
    logBound a (l ++ [mk]) =
      logBound a l + ((mk : ℝ) * Real.log ((mk : ℝ) / (l.getLast hl : ℝ)) +
        Real.log (mk : ℝ) + 1) := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [logBound]
    | cons y ys =>
      have hne : (y :: ys) ≠ [] := List.cons_ne_nil y ys
      have hlast : (x :: y :: ys).getLast hl = (y :: ys).getLast hne := rfl
      change (x : ℝ) * Real.log ((x : ℝ) / a) + Real.log (x : ℝ) + 1 +
          logBound (x : ℝ) ((y :: ys) ++ [mk]) =
        (x : ℝ) * Real.log ((x : ℝ) / a) + Real.log (x : ℝ) + 1 +
          logBound (x : ℝ) (y :: ys) +
        ((mk : ℝ) * Real.log ((mk : ℝ) / ((x :: y :: ys).getLast hl : ℝ)) +
          Real.log (mk : ℝ) + 1)
      rw [ih (x : ℝ) hne, hlast]
      ring

def seqList (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, len + 1 => f i :: seqList f (i + 1) len

lemma seqList_length (f : ℕ → ℕ) (i len : ℕ) : (seqList f i len).length = len := by
  induction len generalizing i with
  | zero => rfl
  | succ len ih => simp [seqList, ih]

lemma seqList_sum (f : ℕ → ℕ) (i len : ℕ) :
    (seqList f i len).sum = ∑ t ∈ Finset.range len, f (i + t) := by
  induction len generalizing i with
  | zero => simp [seqList]
  | succ len ih =>
    rw [seqList, List.sum_cons, ih (i + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; omega

lemma seqList_mem (f : ℕ → ℕ) (i len : ℕ) :
    ∀ x ∈ seqList f i len, ∃ t < len, x = f (i + t) := by
  induction len generalizing i with
  | zero => simp [seqList]
  | succ len ih =>
    intro x hx
    simp only [seqList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, Nat.succ_pos len, by simp⟩
    · obtain ⟨t, ht, rfl⟩ := ih (i + 1) x hx
      exact ⟨t + 1, by omega, by congr 1; omega⟩

lemma seqList_getLast (f : ℕ → ℕ) (i len : ℕ) :
    (seqList f i (len + 1)).getLast (by simp [seqList]) = f (i + len) := by
  induction len generalizing i with
  | zero => simp [seqList]
  | succ len ih =>
    have hne : seqList f (i + 1) (len + 1) ≠ [] := by simp [seqList]
    have hlast : (f i :: seqList f (i + 1) (len + 1)).getLast (List.cons_ne_nil _ _) =
        (seqList f (i + 1) (len + 1)).getLast hne :=
      List.getLast_cons hne
    change (f i :: seqList f (i + 1) (len + 1)).getLast (List.cons_ne_nil _ _) = f (i + (len + 1))
    rw [hlast, ih (i + 1)]
    congr 1; omega

lemma logBound_seqList (f : ℕ → ℕ) :
    ∀ (len i : ℕ) (a : ℝ),
      logBound a (seqList f i len) =
        ∑ t ∈ Finset.range len,
          ((f (i + t) : ℝ) *
              Real.log ((f (i + t) : ℝ) / (if t = 0 then a else (f (i + t - 1) : ℝ))) +
            Real.log (f (i + t) : ℝ) + 1) := by
  intro len
  induction len with
  | zero =>
    intro i a
    simp [seqList, logBound]
  | succ len ih =>
    intro i a
    rw [seqList, logBound, ih (i + 1) (f i : ℝ), Finset.sum_range_succ']
    simp only [Nat.add_zero, ↓reduceIte]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
    simp only [hne, ↓reduceIte]
    have hidx : i + (t + 1) = i + 1 + t := by omega
    rw [hidx]
    by_cases ht : t = 0
    · subst ht
      simp
    · simp only [ht, ↓reduceIte]

noncomputable def Pval (n k i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico i k, L j (n : ℝ)

noncomputable def mValFn (n k i : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / Pval n k i)

lemma Pval_pos {n k i : ℕ} (hL : ∀ m ≤ k, 1 ≤ L m (n : ℝ)) : 0 < Pval n k i :=
  Finset.prod_pos fun j hj => by
    have hj' : j ≤ k := le_of_lt (Finset.mem_Ico.mp hj).2
    linarith [hL j hj']

lemma Pval_ge_Lk1 {n k i : ℕ} (hk : 2 ≤ k) (hik : i ≤ k - 1)
    (hL : ∀ m ≤ k, 1 ≤ L m (n : ℝ)) : L (k - 1) (n : ℝ) ≤ Pval n k i := by
  have hmem : k - 1 ∈ Finset.Ico i k := Finset.mem_Ico.mpr ⟨hik, by omega⟩
  have hLk1_pos : 0 < L (k - 1) (n : ℝ) := by linarith [hL (k - 1) (by omega)]
  have hsplit : Pval n k i =
      L (k - 1) (n : ℝ) * ∏ j ∈ (Finset.Ico i k).erase (k - 1), L j (n : ℝ) :=
    (Finset.mul_prod_erase (Finset.Ico i k) (fun j => L j (n : ℝ)) hmem).symm
  rw [hsplit]
  have hprod1 : 1 ≤ ∏ j ∈ (Finset.Ico i k).erase (k - 1), L j (n : ℝ) := by
    have hconst : (1 : ℝ) = ∏ _j ∈ (Finset.Ico i k).erase (k - 1), (1 : ℝ) := by simp
    rw [hconst]
    exact Finset.prod_le_prod (fun _ _ => zero_le_one) fun j hj =>
      hL j (le_of_lt (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).2)
  nlinarith [hLk1_pos]

lemma Pval_le_logpow {n k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i)
    (hL : ∀ m ≤ k, 1 ≤ L m (n : ℝ)) : Pval n k i ≤ (Real.log (n : ℝ)) ^ k := by
  have hle1 : Pval n k i ≤ ∏ _j ∈ Finset.Ico i k, Real.log (n : ℝ) := by
    refine Finset.prod_le_prod
      (fun j hj => by linarith [hL j (le_of_lt (Finset.mem_Ico.mp hj).2)])
      (fun j hj => ?_)
    have hj1 : 1 ≤ j := le_trans hi1 (Finset.mem_Ico.mp hj).1
    have hjk : j ≤ k := le_of_lt (Finset.mem_Ico.mp hj).2
    have hanti := L_antitone hj1 (fun m hm => hL m (le_trans hm hjk))
    rwa [L_succ, L_zero] at hanti
  rw [Finset.prod_const, Nat.card_Ico] at hle1
  have hpow : (Real.log (n : ℝ)) ^ (k - i) ≤ (Real.log (n : ℝ)) ^ k := by
    refine pow_le_pow_right₀ ?_ (by omega)
    have := hL 1 (by omega); rwa [L_succ, L_zero] at this
  exact le_trans hle1 hpow

lemma Pval_le_n {n k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hn : 1 ≤ n)
    (hL : ∀ m ≤ k, 1 ≤ L m (n : ℝ))
    (hlp : (Real.log (n : ℝ)) ^ k / (n : ℝ) ≤ 1 / (4 * (k : ℝ))) :
    Pval n k i ≤ (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := Pval_le_logpow hk hi1 hL
  have h2 : (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) / (4 * (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlp (le_of_lt hnpos)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hsimp : (Real.log (n : ℝ)) ^ k / (n : ℝ) * (n : ℝ) = (Real.log (n : ℝ)) ^ k := by
      field_simp
    have hsimp2 : 1 / (4 * (k : ℝ)) * (n : ℝ) = (n : ℝ) / (4 * (k : ℝ)) := by ring
    linarith
  have h3 : (n : ℝ) / (4 * (k : ℝ)) ≤ (n : ℝ) := by
    refine div_le_self (le_of_lt hnpos) ?_
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  linarith

lemma Pval_succ {n k i : ℕ} (hik : i < k) :
    Pval n k i = L i (n : ℝ) * Pval n k (i + 1) := by
  unfold Pval
  have hmem : i ∈ Finset.Ico i k := Finset.mem_Ico.mpr ⟨le_rfl, hik⟩
  have herase : (Finset.Ico i k).erase i = Finset.Ico (i + 1) k := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  rw [← Finset.mul_prod_erase _ _ hmem, herase]

lemma Pval_last {n k : ℕ} (hk : 1 ≤ k) : Pval n k (k - 1) = L (k - 1) (n : ℝ) := by
  unfold Pval
  have : Finset.Ico (k - 1) k = {k - 1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [this, Finset.prod_singleton]

lemma mValFn_ge (n k i : ℕ) : (n : ℝ) / Pval n k i ≤ (mValFn n k i : ℝ) :=
  Nat.le_ceil _

lemma mValFn_pos {n k i : ℕ} (hn : 1 ≤ n) (hL : ∀ m ≤ k, 1 ≤ L m (n : ℝ)) :
    1 ≤ mValFn n k i := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 0 < (n : ℝ) / Pval n k i := div_pos hnpos (Pval_pos hL)
  have h2 : (0 : ℝ) < (mValFn n k i : ℝ) := lt_of_lt_of_le h1 (mValFn_ge n k i)
  exact Nat.pos_of_ne_zero (by intro hz; rw [hz] at h2; simp at h2)

lemma mValFn_lt {n k i : ℕ} (hn : 1 ≤ n) (hL : ∀ m ≤ k, 1 ≤ L m (n : ℝ)) :
    (mValFn n k i : ℝ) ≤ (n : ℝ) / Pval n k i + 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt (div_pos hnpos (Pval_pos hL))))

lemma mValFn_le_n {n k i : ℕ} (hk : 2 ≤ k) (hik : i ≤ k - 1) (hn : 2 ≤ n)
    (hL : ∀ m ≤ k, max 4096 (4 * (k : ℝ)) ≤ L m (n : ℝ)) :
    (mValFn n k i : ℝ) ≤ (n : ℝ) := by
  have hLge1 : ∀ m ≤ k, 1 ≤ L m (n : ℝ) := fun m hm =>
    le_trans (by norm_num) (le_trans (le_max_left _ _) (hL m hm))
  have h1 := mValFn_lt (by omega) hLge1 (i := i)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP2 : 2 ≤ Pval n k i := by
    have hge := Pval_ge_Lk1 hk hik hLge1
    have hbig := le_trans (le_max_left _ _) (hL (k - 1) (by omega))
    linarith
  have h2 : (n : ℝ) / Pval n k i ≤ (n : ℝ) / 2 :=
    div_le_div_of_nonneg_left (le_of_lt hnpos) (by norm_num) hP2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma mValFn_step_bound {n k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) (hn : 2 ≤ n)
    (hL : ∀ m ≤ k, max 4096 (4 * (k : ℝ)) ≤ L m (n : ℝ))
    (hlp : (Real.log (n : ℝ)) ^ k / (n : ℝ) ≤ 1 / (4 * (k : ℝ))) :
    (mValFn n k j : ℝ) * Real.log ((mValFn n k j : ℝ) / (mValFn n k (j - 1) : ℝ)) +
        Real.log (mValFn n k j : ℝ) + 1 ≤
      (if j = k - 1 then (n : ℝ) else (n : ℝ) / L (k - 1) (n : ℝ)) +
        (2 * Real.log (n : ℝ) + 3) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLge1 : ∀ m ≤ k, 1 ≤ L m (n : ℝ) := fun m hm =>
    le_trans (by norm_num) (le_trans (le_max_left _ _) (hL m hm))
  have hmj_pos : (0 : ℝ) < (mValFn n k j : ℝ) := by
    have := mValFn_pos (by omega) hLge1 (i := j)
    exact_mod_cast (by omega : 0 < mValFn n k j)
  have hmp_pos : (0 : ℝ) < (mValFn n k (j - 1) : ℝ) := by
    have := mValFn_pos (by omega) hLge1 (i := j - 1)
    exact_mod_cast (by omega : 0 < mValFn n k (j - 1))
  have hPprev : Pval n k (j - 1) = L (j - 1) (n : ℝ) * Pval n k j := by
    have := Pval_succ (n := n) (k := k) (i := j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have hLjm1_pos : 0 < L (j - 1) (n : ℝ) := by linarith [hLge1 (j - 1) (by omega)]
  have hLj_pos : 0 < L j (n : ℝ) := by linarith [hLge1 j (by omega)]
  have hPj_pos : 0 < Pval n k j := Pval_pos hLge1
  have hratio : (mValFn n k j : ℝ) / (mValFn n k (j - 1) : ℝ) ≤
      L (j - 1) (n : ℝ) * (1 + Pval n k j / (n : ℝ)) := by
    have hnum := mValFn_lt (by omega) hLge1 (i := j)
    have hden : (n : ℝ) / (L (j - 1) (n : ℝ) * Pval n k j) ≤ (mValFn n k (j - 1) : ℝ) := by
      simpa [hPprev] using mValFn_ge n k (j - 1)
    have h1 := div_le_div₀ (by positivity) hnum (by positivity) hden
    have h2 : ((n : ℝ) / Pval n k j + 1) / ((n : ℝ) / (L (j - 1) (n : ℝ) * Pval n k j)) =
        L (j - 1) (n : ℝ) * (1 + Pval n k j / (n : ℝ)) := by
      have hne1 : Pval n k j ≠ 0 := ne_of_gt hPj_pos
      have hne2 : L (j - 1) (n : ℝ) ≠ 0 := ne_of_gt hLjm1_pos
      have hne3 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp
    linarith
  have h1p_pos : 0 < 1 + Pval n k j / (n : ℝ) := by positivity
  have hlog_ratio : Real.log ((mValFn n k j : ℝ) / (mValFn n k (j - 1) : ℝ)) ≤
      L j (n : ℝ) + Pval n k j / (n : ℝ) := by
    have h1 := Real.log_le_log (div_pos hmj_pos hmp_pos) hratio
    rw [Real.log_mul (ne_of_gt hLjm1_pos) (ne_of_gt h1p_pos)] at h1
    have h2 : Real.log (L (j - 1) (n : ℝ)) = L j (n : ℝ) := by
      have : j = (j - 1) + 1 := by omega
      conv_rhs => rw [this, L_succ]
    have h3 : Real.log (1 + Pval n k j / (n : ℝ)) ≤ Pval n k j / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos h1p_pos]
    linarith
  have hnum := mValFn_lt (by omega) hLge1 (i := j)
  have hprod_le : (mValFn n k j : ℝ) * Real.log ((mValFn n k j : ℝ) / (mValFn n k (j - 1) : ℝ)) ≤
      ((n : ℝ) / Pval n k j + 1) * (L j (n : ℝ) + Pval n k j / (n : ℝ)) := by
    calc
      (mValFn n k j : ℝ) * Real.log ((mValFn n k j : ℝ) / (mValFn n k (j - 1) : ℝ))
          ≤ (mValFn n k j : ℝ) * (L j (n : ℝ) + Pval n k j / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hmj_pos)
      _ ≤ ((n : ℝ) / Pval n k j + 1) * (L j (n : ℝ) + Pval n k j / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hnum (add_nonneg (le_of_lt hLj_pos) (div_nonneg (le_of_lt hPj_pos) (le_of_lt hnpos)))
  have hLj_le : L j (n : ℝ) ≤ Real.log (n : ℝ) := by
    have := L_antitone (show 1 ≤ j by omega) (fun m hm => hLge1 m (by omega))
    rwa [L_succ, L_zero] at this
  have hPj_div : Pval n k j / (n : ℝ) ≤ 1 :=
    (div_le_one hnpos).mpr (Pval_le_n (by omega) (by omega) (by omega) hLge1 hlp)
  have hlogmj : Real.log (mValFn n k j : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hmj_pos (mValFn_le_n (by omega) hjk hn hL)
  by_cases hjlast : j = k - 1
  · simp only [if_pos hjlast]
    have hPl : Pval n k j = L j (n : ℝ) := by rw [hjlast, Pval_last (by omega)]
    have hexpand : ((n : ℝ) / Pval n k j + 1) * (L j (n : ℝ) + Pval n k j / (n : ℝ)) =
        (n : ℝ) + 1 + L j (n : ℝ) + Pval n k j / (n : ℝ) := by
      rw [hPl]
      have hne1 : L j (n : ℝ) ≠ 0 := ne_of_gt hLj_pos
      have hne2 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp; ring
    linarith
  · simp only [if_neg hjlast]
    have hPcurr : Pval n k j = L j (n : ℝ) * Pval n k (j + 1) := Pval_succ (by omega)
    have hPj1_pos : 0 < Pval n k (j + 1) := Pval_pos hLge1
    have hLk1_pos : 0 < L (k - 1) (n : ℝ) := by linarith [hLge1 (k - 1) (by omega)]
    have hPj1_ge : L (k - 1) (n : ℝ) ≤ Pval n k (j + 1) :=
      Pval_ge_Lk1 (by omega) (by omega) hLge1
    have hexpand : ((n : ℝ) / Pval n k j + 1) * (L j (n : ℝ) + Pval n k j / (n : ℝ)) =
        (n : ℝ) / Pval n k (j + 1) + 1 + L j (n : ℝ) + Pval n k j / (n : ℝ) := by
      rw [hPcurr]
      have hne1 : L j (n : ℝ) ≠ 0 := ne_of_gt hLj_pos
      have hne2 : Pval n k (j + 1) ≠ 0 := ne_of_gt hPj1_pos
      have hne3 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp; ring
    have hdiv_le : (n : ℝ) / Pval n k (j + 1) ≤ (n : ℝ) / L (k - 1) (n : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hnpos) hLk1_pos hPj1_ge
    linarith

lemma logBound_prefix_le {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hL : ∀ m ≤ k, max 4096 (4 * (k : ℝ)) ≤ L m (n : ℝ))
    (hlp : (Real.log (n : ℝ)) ^ k / (n : ℝ) ≤ 1 / (4 * (k : ℝ))) :
    logBound 1 (seqList (mValFn n k) 1 (k - 1)) ≤
      (n : ℝ) + ((k : ℝ) - 2) * ((n : ℝ) / L (k - 1) (n : ℝ)) +
        ((k : ℝ) - 1) * (2 * Real.log (n : ℝ) + 3) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLge1 : ∀ m ≤ k, 1 ≤ L m (n : ℝ) := fun m hm =>
    le_trans (by norm_num) (le_trans (le_max_left _ _) (hL m hm))
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have := hLge1 1 (by omega); rw [L_succ, L_zero] at this; linarith
  have hLk1_pos : 0 < L (k - 1) (n : ℝ) := by linarith [hLge1 (k - 1) (by omega)]
  rw [logBound_seqList]
  by_cases hk2 : k = 2
  · subst hk2
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.add_zero,
      ↓reduceIte, div_one]
    have hm1_pos : (0 : ℝ) < (mValFn n 2 1 : ℝ) := by
      have := mValFn_pos (by omega) hLge1 (i := 1)
      exact_mod_cast (by omega : 0 < mValFn n 2 1)
    have hm1_le : (mValFn n 2 1 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) + 1 := by
      have := mValFn_lt (by omega) hLge1 (i := 1)
      rwa [Pval_last (by omega), L_succ, L_zero] at this
    have hlogm1 : Real.log (mValFn n 2 1 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hm1_pos (mValFn_le_n le_rfl le_rfl hn hL)
    have hmul : (mValFn n 2 1 : ℝ) * Real.log (mValFn n 2 1 : ℝ) ≤ (n : ℝ) + Real.log (n : ℝ) := by
      calc
        (mValFn n 2 1 : ℝ) * Real.log (mValFn n 2 1 : ℝ)
            ≤ ((n : ℝ) / Real.log (n : ℝ) + 1) * Real.log (n : ℝ) :=
          mul_le_mul hm1_le hlogm1 (Real.log_nonneg (by
            have := mValFn_pos (by omega) hLge1 (i := 1); exact_mod_cast this)) (by positivity)
        _ = (n : ℝ) + Real.log (n : ℝ) := by
          have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
          field_simp
    norm_num
    linarith
  · have hk3 : 3 ≤ k := by omega
    have hrange : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [hrange]
    rw [Finset.sum_range_succ]
    have hlast_term :
        (mValFn n k (1 + (k - 2)) : ℝ) *
            Real.log ((mValFn n k (1 + (k - 2)) : ℝ) /
              (if k - 2 = 0 then (1 : ℝ) else (mValFn n k (1 + (k - 2) - 1) : ℝ))) +
          Real.log (mValFn n k (1 + (k - 2)) : ℝ) + 1 ≤
        (n : ℝ) + (2 * Real.log (n : ℝ) + 3) := by
      have hne0 : k - 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hi1 : 1 + (k - 2) = k - 1 := by omega
      have hi2 : k - 1 - 1 = k - 2 := by omega
      rw [hi1]
      have := mValFn_step_bound hk3 (show 2 ≤ k - 1 by omega) le_rfl hn hL hlp
      simpa using this
    have hearlier : ∀ t ∈ Finset.range (k - 2),
        (mValFn n k (1 + t) : ℝ) *
            Real.log ((mValFn n k (1 + t) : ℝ) /
              (if t = 0 then (1 : ℝ) else (mValFn n k (1 + t - 1) : ℝ))) +
          Real.log (mValFn n k (1 + t) : ℝ) + 1 ≤
        (n : ℝ) / L (k - 1) (n : ℝ) + (2 * Real.log (n : ℝ) + 3) := by
      intro t ht
      have htk : t < k - 2 := Finset.mem_range.mp ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [Nat.add_zero, ↓reduceIte, div_one]
        have hm1_pos : (0 : ℝ) < (mValFn n k 1 : ℝ) := by
          have := mValFn_pos (by omega) hLge1 (i := 1)
          exact_mod_cast (by omega : 0 < mValFn n k 1)
        have hP1 : Pval n k 1 = Real.log (n : ℝ) * Pval n k 2 := by
          rw [Pval_succ (by omega), L_succ, L_zero]
        have hP1_ge : Real.log (n : ℝ) * L (k - 1) (n : ℝ) ≤ Pval n k 1 := by
          rw [hP1]
          exact mul_le_mul_of_nonneg_left (Pval_ge_Lk1 hk (by omega) hLge1) (le_of_lt hlog_pos)
        have hm1_le : (mValFn n k 1 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ) * L (k - 1) (n : ℝ)) + 1 := by
          have h1 := mValFn_lt (by omega) hLge1 (i := 1)
          have h2 := div_le_div_of_nonneg_left (le_of_lt hnpos) (mul_pos hlog_pos hLk1_pos) hP1_ge
          linarith
        have hlogm1 : Real.log (mValFn n k 1 : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hm1_pos (mValFn_le_n hk (by omega) hn hL)
        have hmul : (mValFn n k 1 : ℝ) * Real.log (mValFn n k 1 : ℝ) ≤
            (n : ℝ) / L (k - 1) (n : ℝ) + Real.log (n : ℝ) := by
          calc
            (mValFn n k 1 : ℝ) * Real.log (mValFn n k 1 : ℝ)
                ≤ ((n : ℝ) / (Real.log (n : ℝ) * L (k - 1) (n : ℝ)) + 1) * Real.log (n : ℝ) :=
              mul_le_mul hm1_le hlogm1 (Real.log_nonneg (by
                have := mValFn_pos (by omega) hLge1 (i := 1); exact_mod_cast this)) (by positivity)
            _ = (n : ℝ) / L (k - 1) (n : ℝ) + Real.log (n : ℝ) := by
              have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
              field_simp
        linarith
      · simp only [ht0, ↓reduceIte]
        have hjne : 1 + t ≠ k - 1 := by omega
        have := mValFn_step_bound hk3 (show 2 ≤ 1 + t by omega) (show 1 + t ≤ k - 1 by omega) hn hL hlp
        simpa [hjne] using this
    have hsum_earlier :
        ∑ t ∈ Finset.range (k - 2),
          ((mValFn n k (1 + t) : ℝ) *
              Real.log ((mValFn n k (1 + t) : ℝ) /
                (if t = 0 then (1 : ℝ) else (mValFn n k (1 + t - 1) : ℝ))) +
            Real.log (mValFn n k (1 + t) : ℝ) + 1) ≤
        ((k : ℝ) - 2) * ((n : ℝ) / L (k - 1) (n : ℝ) + (2 * Real.log (n : ℝ) + 3)) := by
      calc
        _ ≤ ∑ _t ∈ Finset.range (k - 2),
              ((n : ℝ) / L (k - 1) (n : ℝ) + (2 * Real.log (n : ℝ) + 3)) :=
          Finset.sum_le_sum hearlier
        _ = ((k - 2 : ℕ) : ℝ) * ((n : ℝ) / L (k - 1) (n : ℝ) + (2 * Real.log (n : ℝ) + 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((k : ℝ) - 2) * ((n : ℝ) / L (k - 1) (n : ℝ) + (2 * Real.log (n : ℝ) + 3)) := by
          rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    linarith

lemma upper_deficit_pointwise {k n : ℕ} (hk : 2 ≤ k)
    (hL : ∀ m ≤ k, max 4096 (4 * (k : ℝ)) ≤ L m (n : ℝ))
    (hn : max 8 (4 * k) ≤ n)
    (hlp : (Real.log (n : ℝ)) ^ k / (n : ℝ) ≤ 1 / (4 * (k : ℝ))) :
    ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) - L k (n : ℝ) ≤
      1 + ((k : ℝ) - 2) / L (k - 1) (n : ℝ) +
        ((k : ℝ) * (2 * Real.log (n : ℝ) + 3)) / (n : ℝ) := by
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  have hn4k : 4 * k ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLge1 : ∀ m ≤ k, 1 ≤ L m (n : ℝ) := fun m hm =>
    le_trans (by norm_num) (le_trans (le_max_left _ _) (hL m hm))
  have hLge4k : ∀ m ≤ k, 4 * (k : ℝ) ≤ L m (n : ℝ) := fun m hm =>
    le_trans (le_max_right _ _) (hL m hm)
  have hLk1_pos : 0 < L (k - 1) (n : ℝ) := by linarith [hLge1 (k - 1) (by omega)]
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have := hLge1 1 (by omega); rw [L_succ, L_zero] at this; linarith
  let prefixList : List ℕ := seqList (mValFn n k) 1 (k - 1)
  have hpref_ne : prefixList ≠ [] := by
    have : k - 1 = (k - 2) + 1 := by omega
    show seqList (mValFn n k) 1 (k - 1) ≠ []
    rw [this]; simp [seqList]
  have hpref_sum_le : (prefixList.sum : ℝ) ≤ (n : ℝ) / 2 := by
    show ((seqList (mValFn n k) 1 (k - 1)).sum : ℝ) ≤ (n : ℝ) / 2
    rw [seqList_sum, Nat.cast_sum]
    have hterm : ∀ t ∈ Finset.range (k - 1),
        (mValFn n k (1 + t) : ℝ) ≤ (n : ℝ) / (4 * (k : ℝ)) + 1 := by
      intro t ht
      have htk : t < k - 1 := Finset.mem_range.mp ht
      have h1 := mValFn_lt (by omega) hLge1 (i := 1 + t)
      have h2 : (n : ℝ) / Pval n k (1 + t) ≤ (n : ℝ) / (4 * (k : ℝ)) :=
        div_le_div_of_nonneg_left (le_of_lt hnpos) (by positivity)
          (le_trans (hLge4k (k - 1) (by omega)) (Pval_ge_Lk1 hk (by omega) hLge1))
      linarith
    calc
      ∑ t ∈ Finset.range (k - 1), (mValFn n k (1 + t) : ℝ)
          ≤ ∑ _t ∈ Finset.range (k - 1), ((n : ℝ) / (4 * (k : ℝ)) + 1) :=
        Finset.sum_le_sum hterm
      _ = ((k - 1 : ℕ) : ℝ) * ((n : ℝ) / (4 * (k : ℝ)) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((n : ℝ) / (4 * (k : ℝ)) + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (by omega : k - 1 ≤ k)
      _ = (n : ℝ) / 4 + (k : ℝ) := by
        have hkne : (k : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ (n : ℝ) / 2 := by
        have : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4k
        linarith
  have hpref_sum_nat : prefixList.sum + 1 ≤ n - 1 := by
    have h1 : (prefixList.sum : ℝ) + 2 ≤ (n : ℝ) := by
      have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
      linarith
    have h2 : prefixList.sum + 2 ≤ n := by exact_mod_cast h1
    omega
  let mk : ℕ := (n - 1) - prefixList.sum
  let ms : List ℕ := prefixList ++ [mk]
  have hmk_pos : 1 ≤ mk := by omega
  have hmk_le_n : (mk : ℝ) ≤ (n : ℝ) := by
    have : mk ≤ n := by omega
    exact_mod_cast this
  have hms_len : ms.length = k := by
    show (prefixList ++ [mk]).length = k
    rw [List.length_append, seqList_length]
    simp only [List.length_singleton]
    omega
  have hms_sum : ms.sum = n - 1 := by
    show (prefixList ++ [mk]).sum = n - 1
    rw [List.sum_append, List.sum_singleton]
    omega
  have hms_pos : ∀ m ∈ ms, 1 ≤ m := by
    intro m hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨t, _, rfl⟩ := seqList_mem (mValFn n k) 1 (k - 1) m hm
      exact mValFn_pos (by omega) hLge1
    · exact hmk_pos
  have hg_ge : n * pathWeight 1 ms ≤ g n k := by
    rw [g_eq_layers]
    refine Nat.mul_le_mul_left n ?_
    have hpw := pathWeight_le_layers 1 ms
    rwa [hms_len, hms_sum] at hpw
  have hpw_pos : (0 : ℝ) < (pathWeight 1 ms : ℝ) := by
    have := pathWeight_pos 1 le_rfl ms hms_pos
    exact_mod_cast (by omega : 0 < pathWeight 1 ms)
  have hlog_g_ge : (n : ℝ) * Real.log (n : ℝ) - logBound 1 ms ≤ Real.log (g n k : ℝ) := by
    have h1 : Real.log ((n * pathWeight 1 ms : ℕ) : ℝ) ≤ Real.log (g n k : ℝ) :=
      Real.log_le_log (by push_cast; exact mul_pos hnpos hpw_pos) (by exact_mod_cast hg_ge)
    have h2 := log_sub_log_pathWeight_le 1 le_rfl ms hms_pos
    rw [hms_sum] at h2
    have hst := log_factorial_lower n (by omega)
    have hfact : Real.log (n.factorial : ℝ) =
        Real.log (n : ℝ) + Real.log ((n - 1).factorial : ℝ) := by
      have hf : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        have := Nat.mul_factorial_pred (show n ≠ 0 by omega)
        exact_mod_cast this.symm
      rw [hf, Real.log_mul (ne_of_gt hnpos) (by exact_mod_cast Nat.factorial_ne_zero (n - 1))]
    have hnpw : Real.log ((n * pathWeight 1 ms : ℕ) : ℝ) =
        Real.log (n : ℝ) + Real.log (pathWeight 1 ms : ℝ) := by
      push_cast
      rw [Real.log_mul (ne_of_gt hnpos) (ne_of_gt hpw_pos)]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [hsub] at h2
    simp only [Nat.cast_one] at h2
    linarith
  have hlast_eq : prefixList.getLast hpref_ne = mValFn n k (k - 1) := by
    have hlen : k - 1 = (k - 2) + 1 := by omega
    have h1 := seqList_getLast (mValFn n k) 1 (k - 2)
    have h2 : 1 + (k - 2) = k - 1 := by omega
    rw [h2] at h1
    simpa [prefixList, hlen] using h1
  have hlogBound_split : logBound 1 ms =
      logBound 1 prefixList +
        ((mk : ℝ) * Real.log ((mk : ℝ) / (mValFn n k (k - 1) : ℝ)) + Real.log (mk : ℝ) + 1) := by
    show logBound 1 (prefixList ++ [mk]) = _
    rw [logBound_append 1 prefixList hpref_ne mk, hlast_eq]
  have hmk_term : (mk : ℝ) * Real.log ((mk : ℝ) / (mValFn n k (k - 1) : ℝ)) + Real.log (mk : ℝ) + 1 ≤
      (n : ℝ) * L k (n : ℝ) + Real.log (n : ℝ) + 1 := by
    have hmk_posR : (0 : ℝ) < (mk : ℝ) := by exact_mod_cast (by omega : 0 < mk)
    have hmk1_posR : (0 : ℝ) < (mValFn n k (k - 1) : ℝ) := by
      have := mValFn_pos (by omega) hLge1 (i := k - 1)
      exact_mod_cast (by omega : 0 < mValFn n k (k - 1))
    have hratio : (mk : ℝ) / (mValFn n k (k - 1) : ℝ) ≤ L (k - 1) (n : ℝ) := by
      have hge := mValFn_ge n k (k - 1)
      rw [Pval_last (by omega)] at hge
      have h1 : (mk : ℝ) / (mValFn n k (k - 1) : ℝ) ≤ (n : ℝ) / ((n : ℝ) / L (k - 1) (n : ℝ)) :=
        div_le_div₀ (le_of_lt hnpos) hmk_le_n (div_pos hnpos hLk1_pos) hge
      have h2 : (n : ℝ) / ((n : ℝ) / L (k - 1) (n : ℝ)) = L (k - 1) (n : ℝ) := by
        field_simp
      linarith
    have hlog_ratio : Real.log ((mk : ℝ) / (mValFn n k (k - 1) : ℝ)) ≤ L k (n : ℝ) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk_eq, L_succ]
      exact Real.log_le_log (div_pos hmk_posR hmk1_posR) hratio
    have hmul : (mk : ℝ) * Real.log ((mk : ℝ) / (mValFn n k (k - 1) : ℝ)) ≤ (n : ℝ) * L k (n : ℝ) := by
      have hLk_nonneg : 0 ≤ L k (n : ℝ) := by linarith [hLge1 k le_rfl]
      calc
        (mk : ℝ) * Real.log ((mk : ℝ) / (mValFn n k (k - 1) : ℝ))
            ≤ (mk : ℝ) * L k (n : ℝ) := mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hmk_posR)
        _ ≤ (n : ℝ) * L k (n : ℝ) := mul_le_mul_of_nonneg_right hmk_le_n hLk_nonneg
    have hlogmk : Real.log (mk : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hmk_posR hmk_le_n
    linarith
  have hpref_bound := logBound_prefix_le hk (by omega) hL hlp
  have hlogBound_total : logBound 1 ms ≤
      (n : ℝ) * L k (n : ℝ) + (n : ℝ) + ((k : ℝ) - 2) * ((n : ℝ) / L (k - 1) (n : ℝ)) +
        (k : ℝ) * (2 * Real.log (n : ℝ) + 3) := by
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := le_of_lt hlog_pos
    linarith
  have hsimp_h : ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) =
      Real.log (n : ℝ) - Real.log (g n k : ℝ) / (n : ℝ) := by
    unfold h
    have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp
  rw [hsimp_h]
  have hdiv : Real.log (n : ℝ) - Real.log (g n k : ℝ) / (n : ℝ) ≤ logBound 1 ms / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlog_g_ge (le_of_lt hnpos)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have h2 : ((n : ℝ) * Real.log (n : ℝ) - logBound 1 ms) / (n : ℝ) =
        Real.log (n : ℝ) - logBound 1 ms / (n : ℝ) := by field_simp
    linarith
  have hdiv2 : logBound 1 ms / (n : ℝ) ≤
      L k (n : ℝ) + 1 + ((k : ℝ) - 2) / L (k - 1) (n : ℝ) +
        ((k : ℝ) * (2 * Real.log (n : ℝ) + 3)) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlogBound_total (le_of_lt hnpos)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hLk1ne : L (k - 1) (n : ℝ) ≠ 0 := ne_of_gt hLk1_pos
    have h2 : ((n : ℝ) * L k (n : ℝ) + (n : ℝ) + ((k : ℝ) - 2) * ((n : ℝ) / L (k - 1) (n : ℝ)) +
        (k : ℝ) * (2 * Real.log (n : ℝ) + 3)) / (n : ℝ) =
        L k (n : ℝ) + 1 + ((k : ℝ) - 2) / L (k - 1) (n : ℝ) +
          ((k : ℝ) * (2 * Real.log (n : ℝ) + 3)) / (n : ℝ) := by
      field_simp
    linarith
  linarith

lemma eventually_upper_deficit (k : ℕ) (hk : 2 ≤ k) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) - L k (n : ℝ) ≤ 1 + ε := by
  intro ε hε
  have h_inv_Lk1 : Tendsto (fun n : ℕ => ((k : ℝ) - 2) / L (k - 1) (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_L (k - 1))
  have h_tail : Tendsto (fun n : ℕ => ((k : ℝ) * (2 * Real.log (n : ℝ) + 3)) / (n : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (2 * (k : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) + (3 * (k : ℝ)) * (1 / (n : ℝ)))
        atTop (nhds ((2 * (k : ℝ)) * 0 + (3 * (k : ℝ)) * 0)) :=
      ((tendsto_log_div_self_comp tendsto_natCast_atTop_atTop).const_mul _).add
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul _)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun n => by ring
  have h_comb : Tendsto (fun n : ℕ =>
      1 + ((k : ℝ) - 2) / L (k - 1) (n : ℝ) +
        ((k : ℝ) * (2 * Real.log (n : ℝ) + 3)) / (n : ℝ)) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h_inv_Lk1).add h_tail
  have h_logpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ k / (n : ℝ) ≤ 1 / (4 * (k : ℝ)) :=
    (tendsto_log_pow_div_self k).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_L_ge k (max 4096 (4 * (k : ℝ))),
    Filter.eventually_ge_atTop (max 8 (4 * k)),
    h_logpow,
    h_comb.eventually (Iic_mem_nhds (show 1 < 1 + ε by linarith))] with n hL hn hlp hval
  exact le_trans (upper_deficit_pointwise hk hL hn hlp) hval

end LowerBound

section MainAssembly

lemma fixed_k_tendsto (k : ℕ) (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) - (Real.log^[k]) (n : ℝ))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := eventually_lower_deficit k hk (ε / 2) (half_pos hε)
  have hhi := eventually_upper_deficit k hk (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlo.and hhi)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  simp only [L] at h1 h2
  constructor <;> linarith

lemma uniform_bounds :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k → k < n →
      (n : ℝ) - (n : ℝ) * (Real.log (Real.log (n : ℝ)) + 1 + ε) / Real.log (n : ℝ) ≤ h n k ∧
      h n k ≤ (n : ℝ) - 1 := by
  intro ε hε
  have h2 := eventually_upper_deficit 2 le_rfl ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h2.and (Filter.eventually_ge_atTop 3))
  refine ⟨N, fun n hn k hk2 hkn => ?_⟩
  obtain ⟨hub, hn3⟩ := hN n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL2 : L 2 (n : ℝ) = Real.log (Real.log (n : ℝ)) := by simp [L]
  rw [hL2] at hub
  have hlow2 : (n : ℝ) - (n : ℝ) * (Real.log (Real.log (n : ℝ)) + 1 + ε) / Real.log (n : ℝ) ≤
      h n 2 := by
    have h1 : ((n : ℝ) - h n 2) * Real.log (n : ℝ) / (n : ℝ) ≤
        Real.log (Real.log (n : ℝ)) + 1 + ε := by linarith
    have h2' := mul_le_mul_of_nonneg_left h1 (le_of_lt hnpos)
    have h3 : (n : ℝ) * (((n : ℝ) - h n 2) * Real.log (n : ℝ) / (n : ℝ)) =
        ((n : ℝ) - h n 2) * Real.log (n : ℝ) := by
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp
    have h4 := div_le_div_of_nonneg_right (show ((n : ℝ) - h n 2) * Real.log (n : ℝ) ≤
        (n : ℝ) * (Real.log (Real.log (n : ℝ)) + 1 + ε) by linarith) (le_of_lt hlogpos)
    have h5 : ((n : ℝ) - h n 2) * Real.log (n : ℝ) / Real.log (n : ℝ) = (n : ℝ) - h n 2 :=
      mul_div_cancel_right₀ _ (ne_of_gt hlogpos)
    linarith
  have hle_k : h n 2 ≤ h n k := h_mono n 2 k (by omega) hk2 hkn
  have hk_le_pred : h n k ≤ h n (n - 1) := h_mono n k (n - 1) (by omega) (by omega) (by omega)
  have hpred : h n (n - 1) = (n : ℝ) - 1 := (h_boundary n (by omega)).2
  exact ⟨le_trans hlow2 hle_k, hpred ▸ hk_le_pred⟩

end MainAssembly

end OMA.P_mo_508368_c3

theorem OMA.solution : type_of% @OMA.S_mo_508368_c3.main :=
  ⟨OMA.P_mo_508368_c3.h_boundary,
   OMA.P_mo_508368_c3.h_mono,
   OMA.P_mo_508368_c3.fixed_k_tendsto,
   OMA.P_mo_508368_c3.uniform_bounds⟩
