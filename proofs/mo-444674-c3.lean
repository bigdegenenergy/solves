import OMAStatements.S_mo_444674_c3

/-!
Proof of `OMA.S_mo_444674_c3.main`.

The single-relation lemmas for `n = 2` and `n ≥ 3` (`pt`, `TY`, `PY`, `prod_exp_mul`,
`memT_iff`, `as_exp`, `orb_sub`, `zpow_split`, `prod_split`, `T_sub_P`, `P_sub_T`,
`uncountable_slice`, `countable_slice`, `orb_zero`, `exp_lin`, `three_ne`, `two_T_iff`,
`pt_ne`, `zero_mem_P`, `update_mem_P`, `two_P_iff`, `flow`, `f_surj`, `f_inj`,
`transfer`, `torus_eq`, `poly_eq`) are reused from `mo-444674-c2`.
-/

namespace OMA.P_mo_444674_c3

open Matrix Complex OMA.S_mo_444674_c3

-- Part A: Diagonal-coordinate helpers and single-relation lemmas (reused from mo-444674-c2)

noncomputable def pt {n : ℕ} (ev y₀ : Fin n → ℂ) (t : ℂ) : Fin n → ℂ :=
  fun i => Complex.exp (t * ev i) * y₀ i

def TY {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∀ i, y i ≠ 0) ∧ ∏ i, y i ^ a i = ∏ i, y₀ i ^ a i}

def PY {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∏ i, y i ^ (a i).toNat) * (∏ i, y₀ i ^ (-a i).toNat) =
    (∏ i, y₀ i ^ (a i).toNat) * ∏ i, y i ^ (-a i).toNat}

def ATY {n : ℕ} (ev y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∀ i, y i = 0 ↔ y₀ i = 0) ∧
    ∀ a : Fin n → ℤ, (∀ i, y₀ i = 0 → a i = 0) →
      ∑ i, (a i : ℂ) * ev i = 0 → ∏ i, y i ^ a i = ∏ i, y₀ i ^ a i}

def APY {n : ℕ} (ev y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∀ i, y₀ i = 0 → y i = 0) ∧
    ∀ a : Fin n → ℤ, (∀ i, y₀ i = 0 → a i = 0) →
      ∑ i, (a i : ℂ) * ev i = 0 →
        (∏ i, y i ^ (a i).toNat) * (∏ i, y₀ i ^ (-a i).toNat) =
          (∏ i, y₀ i ^ (a i).toNat) * ∏ i, y i ^ (-a i).toNat}

theorem prod_exp_mul {n : ℕ} (a : Fin n → ℤ) (s y₀ : Fin n → ℂ) :
    ∏ i, (Complex.exp (s i) * y₀ i) ^ a i =
      Complex.exp (∑ i, (a i : ℂ) * s i) * ∏ i, y₀ i ^ a i := by
  rw [Complex.exp_sum]
  simp only [mul_zpow, Finset.prod_mul_distrib, Complex.exp_int_mul]

theorem memT_iff {n : ℕ} (a : Fin n → ℤ) (s y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) :
    (fun i => Complex.exp (s i) * y₀ i) ∈ TY a y₀ ↔
      Complex.exp (∑ i, (a i : ℂ) * s i) = 1 := by
  have hp : ∏ i, y₀ i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h₀ i)
  simp only [TY, Set.mem_ofPred_eq, prod_exp_mul]
  constructor
  · rintro ⟨-, h⟩
    exact (mul_eq_right₀ hp).mp h
  · intro h
    exact ⟨fun i => mul_ne_zero (Complex.exp_ne_zero _) (h₀ i), by rw [h, one_mul]⟩

theorem as_exp {n : ℕ} (y y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    y = fun i => Complex.exp (Complex.log (y i / y₀ i)) * y₀ i := by
  funext i
  rw [Complex.exp_log (div_ne_zero (hy i) (h₀ i)), div_mul_cancel₀ _ (h₀ i)]

theorem orb_sub {n : ℕ} (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) : Set.range (pt ev y₀) ⊆ TY a y₀ := by
  rintro _ ⟨t, rfl⟩
  have := (memT_iff a (fun i => t * ev i) y₀ h₀).mpr (by
    have : ∑ i, (a i : ℂ) * (t * ev i) = t * ∑ i, (a i : ℂ) * ev i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrel, mul_zero, Complex.exp_zero])
  exact this

theorem zpow_split (z : ℂ) (k : ℤ) : z ^ k = z ^ k.toNat / z ^ (-k).toNat := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simp
  · simp [_root_.zpow_neg]

theorem prod_split {n : ℕ} (a : Fin n → ℤ) (y : Fin n → ℂ) :
    ∏ i, y i ^ a i = (∏ i, y i ^ (a i).toNat) / ∏ i, y i ^ (-a i).toNat := by
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_split _ _

theorem T_sub_P {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) :
    TY a y₀ ⊆ PY a y₀ := by
  rintro y ⟨hy, h⟩
  have n1 : ∏ i, y i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i)
  have n2 : ∏ i, y₀ i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h₀ i)
  rw [prod_split, prod_split, div_eq_div_iff n1 n2] at h
  show _ = _
  linear_combination h

theorem P_sub_T {n : ℕ} (a : Fin n → ℤ) (y₀ y : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hy : ∀ i, y i ≠ 0) (h : y ∈ PY a y₀) : y ∈ TY a y₀ := by
  have n1 : ∏ i, y i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i)
  have n2 : ∏ i, y₀ i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h₀ i)
  refine ⟨hy, ?_⟩
  rw [prod_split, prod_split, div_eq_div_iff n1 n2]
  have h' := h
  simp only [PY, Set.mem_ofPred_eq] at h'
  linear_combination h'

theorem uncountable_slice {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0)
    (k l : Fin n) (hkl : k ≠ l) :
    ¬ {y | y ∈ TY a y₀ ∧ ∀ i, i ≠ k → i ≠ l → y i = y₀ i}.Countable := by
  obtain ⟨c, hc, hsupp, m, hm⟩ : ∃ c : Fin n → ℤ, ∑ i, a i * c i = 0 ∧
      (∀ i, i ≠ k → i ≠ l → c i = 0) ∧ ∃ m, c m ≠ 0 := by
    by_cases hl : a l = 0
    · refine ⟨Pi.single l 1, ?_, ?_, l, by simp⟩
      · simp [Pi.single_apply, hl]
      · intro i _ hil; simp [hil]
    · refine ⟨Pi.single k (a l) - Pi.single l (a k), ?_, ?_, k, ?_⟩
      · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      · intro i hik hil; simp [hik, hil]
      · simp [hkl, hl]
  intro hcount
  let g : ℝ → Fin n → ℂ := fun σ i => Complex.exp (((σ * c i : ℝ)) : ℂ) * y₀ i
  have hg : ∀ σ, g σ ∈ {y | y ∈ TY a y₀ ∧ ∀ i, i ≠ k → i ≠ l → y i = y₀ i} := by
    intro σ
    refine ⟨(memT_iff a _ y₀ h₀).mpr ?_, ?_⟩
    · have : ∑ i, (a i : ℂ) * ((σ * c i : ℝ) : ℂ) = ((σ * ((∑ i, a i * c i : ℤ) : ℝ) : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hc]; simp
    · intro i hik hil
      simp [g, hsupp i hik hil]
  have hinj : Function.Injective g := by
    intro σ₁ σ₂ h
    have := congrFun h m
    simp only [g] at this
    have e := mul_right_cancel₀ (h₀ m) this
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at e
    have e2 := Real.exp_injective e
    have hm' : (c m : ℝ) ≠ 0 := by exact_mod_cast hm
    exact mul_right_cancel₀ hm' e2
  have : (Set.range g).Countable := hcount.mono (by rintro _ ⟨σ, rfl⟩; exact hg σ)
  have hu : (Set.univ : Set ℝ).Countable := by
    have := (this.image (Function.invFun g))
    refine this.mono ?_
    intro σ _
    exact ⟨g σ, ⟨σ, rfl⟩, Function.leftInverse_invFun hinj σ⟩
  exact Cardinal.not_countable_real hu

theorem countable_slice {n : ℕ} (ev y₀ : Fin n → ℂ) (j : Fin n) (hj : ev j ≠ 0)
    (h₀ : y₀ j ≠ 0) :
    {y | y ∈ Set.range (pt ev y₀) ∧ y j = y₀ j}.Countable := by
  refine (Set.countable_range fun m : ℤ => pt ev y₀ (m * (2 * Real.pi * I) / ev j)).mono ?_
  rintro _ ⟨⟨t, rfl⟩, h⟩
  simp only [pt] at h
  have h1 : Complex.exp (t * ev j) = 1 := by
    have := h
    rwa [mul_eq_right₀ h₀] at this
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨m, ?_⟩
  simp only
  congr 1
  rw [← hm, mul_div_cancel_right₀ _ hj]

theorem orb_zero {n : ℕ} (ev y₀ : Fin n → ℂ) (hev : ev = 0) :
    Set.range (pt ev y₀) ⊆ {y₀} := by
  rintro _ ⟨t, rfl⟩
  subst hev
  funext i
  simp [pt]

theorem exp_lin {n : ℕ} (b : Fin n → ℤ) (x s : Fin n → ℂ)
    (h : ∀ i, Complex.exp (x i) = Complex.exp (s i)) :
    Complex.exp (∑ i, (b i : ℂ) * x i) = Complex.exp (∑ i, (b i : ℂ) * s i) := by
  simp only [Complex.exp_sum, Complex.exp_int_mul, h]

theorem three_ne {n : ℕ} (hn : 3 ≤ n) (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ)
    (h₀ : ∀ i, y₀ i ≠ 0) : Set.range (pt ev y₀) ≠ TY a y₀ := by
  intro hEq
  obtain ⟨j, hC⟩ : ∃ j, {y | y ∈ Set.range (pt ev y₀) ∧ y j = y₀ j}.Countable := by
    by_cases h : ∃ j, ev j ≠ 0
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, countable_slice ev y₀ j hj (h₀ j)⟩
    · push Not at h
      have hev : ev = 0 := funext h
      exact ⟨⟨0, by omega⟩,
        (Set.countable_singleton y₀).mono fun y hy => orb_zero ev y₀ hev hy.1⟩
  have hcard : 1 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hcard
  apply uncountable_slice a y₀ h₀ k l hkl
  refine hC.mono ?_
  rintro y ⟨hyT, hy⟩
  exact ⟨hEq ▸ hyT, hy j (Finset.ne_of_mem_erase hk).symm (Finset.ne_of_mem_erase hl).symm⟩

theorem two_T_iff (ev y₀ : Fin 2 → ℂ) (a : Fin 2 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = TY a y₀ ↔ ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 := by
  rw [Fin.sum_univ_two] at hrel
  have hB := Int.gcd_eq_gcd_ab (a 0) (a 1)
  set g0 := Int.gcdA (a 0) (a 1)
  set g1 := Int.gcdB (a 0) (a 1)
  constructor
  · intro h
    constructor
    · intro hev
      apply uncountable_slice a y₀ h₀ 0 1 (by decide)
      refine (Set.countable_singleton y₀).mono ?_
      rintro y ⟨hyT, -⟩
      exact orb_zero ev y₀ hev (h ▸ hyT)
    · by_contra hd
      set d := Int.gcd (a 0) (a 1) with hd_def
      have hd0 : d ≠ 0 := by
        intro h0
        rw [hd_def, Int.gcd_eq_zero_iff] at h0
        apply ha; funext i; fin_cases i
        · exact h0.1
        · exact h0.2
      obtain ⟨b0, hb0⟩ := Int.gcd_dvd_left (a 0) (a 1)
      obtain ⟨b1, hb1⟩ := Int.gcd_dvd_right (a 0) (a 1)
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      let s : Fin 2 → ℂ := ![2 * Real.pi * I * g0 / d, 2 * Real.pi * I * g1 / d]
      have hz : (fun i => Complex.exp (s i) * y₀ i) ∈ TY a y₀ := by
        rw [memT_iff a s y₀ h₀, Fin.sum_univ_two]
        have hBC : (d : ℂ) = (a 0 : ℂ) * g0 + (a 1 : ℂ) * g1 := by exact_mod_cast hB
        have : (a 0 : ℂ) * s 0 + (a 1 : ℂ) * s 1 = 2 * Real.pi * I := by
          simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (a 0 : ℂ) * (2 * Real.pi * I * g0 / d) + (a 1 : ℂ) * (2 * Real.pi * I * g1 / d)
              = 2 * Real.pi * I * (((a 0 : ℂ) * g0 + (a 1 : ℂ) * g1) / d) by ring, ← hBC,
            div_self hdC, mul_one]
        rw [this, Complex.exp_two_pi_mul_I]
      rw [← h] at hz
      obtain ⟨t, ht⟩ := hz
      have hx : ∀ i, Complex.exp (t * ev i) = Complex.exp (s i) := fun i =>
        mul_right_cancel₀ (h₀ i) (congrFun ht i)
      have e := exp_lin ![b0, b1] (fun i => t * ev i) s hx
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
      have hb0C : (a 0 : ℂ) = d * b0 := by exact_mod_cast hb0
      have hb1C : (a 1 : ℂ) = d * b1 := by exact_mod_cast hb1
      have l1 : (b0 : ℂ) * (t * ev 0) + (b1 : ℂ) * (t * ev 1) = 0 := by
        have : (d : ℂ) * ((b0 : ℂ) * ev 0 + (b1 : ℂ) * ev 1) = 0 := by
          linear_combination hrel - ev 0 * hb0C - ev 1 * hb1C
        have := (mul_eq_zero.mp this).resolve_left hdC
        linear_combination t * this
      have hBC : (d : ℂ) = (a 0 : ℂ) * g0 + (a 1 : ℂ) * g1 := by exact_mod_cast hB
      have l2 : (b0 : ℂ) * s 0 + (b1 : ℂ) * s 1 = 2 * Real.pi * I / d := by
        simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hbg : (b0 : ℂ) * g0 + b1 * g1 = 1 := by
          have : (d : ℂ) * ((b0 : ℂ) * g0 + b1 * g1 - 1) = 0 := by
            linear_combination hBC.symm - g0 * hb0C - g1 * hb1C
          linear_combination (mul_eq_zero.mp this).resolve_left hdC
        rw [show (b0 : ℂ) * (2 * Real.pi * I * g0 / d) + (b1 : ℂ) * (2 * Real.pi * I * g1 / d)
            = 2 * Real.pi * I * ((b0 : ℂ) * g0 + b1 * g1) / d by ring, hbg, mul_one]
      rw [l1, l2, Complex.exp_zero] at e
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp e.symm
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (1 : ℂ) = m * d := by
        have h2 := hm
        rw [div_eq_iff hdC] at h2
        exact mul_right_cancel₀ hpi (by linear_combination h2)
      have h1' : (d : ℤ) * m = 1 := by
        have : ((m * d : ℤ) : ℂ) = 1 := by push_cast; exact h1.symm
        have := (Int.cast_eq_one).mp this
        linarith
      exact hd (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) h1')
  · rintro ⟨hev, hg⟩
    apply le_antisymm (orb_sub ev y₀ a h₀ (by rw [Fin.sum_univ_two]; exact hrel))
    rintro y ⟨hy, hyT⟩
    have hrep := as_exp y y₀ h₀ hy
    set S : Fin 2 → ℂ := fun i => Complex.log (y i / y₀ i)
    have hmem : (fun i => Complex.exp (S i) * y₀ i) ∈ TY a y₀ := hrep ▸ ⟨hy, hyT⟩
    rw [memT_iff a S y₀ h₀, Fin.sum_univ_two] at hmem
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hmem
    have hBC : (1 : ℂ) = (a 0 : ℂ) * g0 + (a 1 : ℂ) * g1 := by
      have : ((Int.gcd (a 0) (a 1) : ℤ) : ℂ) = ((a 0 * g0 + a 1 * g1 : ℤ) : ℂ) := by
        rw [← hB]
      rw [hg] at this; push_cast at this; exact this
    set μ : ℂ := ev 1 * g0 - ev 0 * g1
    have e0 : ev 0 = -(a 1 : ℂ) * μ := by linear_combination ev 0 * hBC + g0 * hrel
    have e1 : ev 1 = (a 0 : ℂ) * μ := by linear_combination ev 1 * hBC + g1 * hrel
    have hμ : μ ≠ 0 := by
      intro h0; apply hev; funext i; fin_cases i
      · simp [e0, h0]
      · simp [e1, h0]
    set N : ℂ := -(g1 : ℂ) * S 0 + g0 * S 1
    refine ⟨N / μ, ?_⟩
    rw [hrep]
    funext i
    simp only [pt]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hN : N / μ * μ = N := div_mul_cancel₀ _ hμ
    fin_cases i
    · refine ⟨-(g0 * m), ?_⟩
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e0]; push_cast
      linear_combination (-(a 1 : ℂ)) * hN - g0 * hm - S 0 * hBC
    · refine ⟨-(g1 * m), ?_⟩
      simp only [Fin.mk_one, Fin.isValue]
      rw [e1]; push_cast
      linear_combination ((a 0 : ℂ)) * hN - g1 * hm - S 1 * hBC

theorem pt_ne {n : ℕ} (ev y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) (t : ℂ) (i : Fin n) :
    pt ev y₀ t i ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (h₀ i)

theorem zero_mem_P {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (i j : Fin n)
    (hi : (a i).toNat ≠ 0) (hj : (-a j).toNat ≠ 0) : (0 : Fin n → ℂ) ∈ PY a y₀ := by
  have h1 : ∏ k, (0 : Fin n → ℂ) k ^ (a k).toNat = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
  have h2 : ∏ k, (0 : Fin n → ℂ) k ^ (-a k).toNat = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
  show _ = _
  rw [h1, h2, zero_mul, mul_zero]

theorem update_mem_P {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (i : Fin n) (hi : a i = 0) :
    Function.update y₀ i 0 ∈ PY a y₀ := by
  have key : ∀ e : Fin n → ℕ, e i = 0 →
      ∏ k, (Function.update y₀ i 0) k ^ e k = ∏ k, y₀ k ^ e k := by
    intro e he
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [he]
    · simp [Function.update_of_ne hk]
  show _ = _
  rw [key (fun k => (a k).toNat) (by simp [hi]), key (fun k => (-a k).toNat) (by simp [hi])]

theorem two_P_iff (ev y₀ : Fin 2 → ℂ) (a : Fin 2 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = PY a y₀ ↔
      ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 ∧ 0 < a 0 * a 1 := by
  constructor
  · intro h
    have hT : Set.range (pt ev y₀) = TY a y₀ :=
      le_antisymm (orb_sub ev y₀ a h₀ hrel) (h ▸ T_sub_P a y₀ h₀)
    obtain ⟨hev, hg⟩ := (two_T_iff ev y₀ a h₀ ha hrel).mp hT
    refine ⟨hev, hg, ?_⟩
    by_contra hs
    have bad : ∃ y ∈ PY a y₀, ∃ i, y i = 0 := by
      by_cases h0 : a 0 = 0
      · exact ⟨_, update_mem_P a y₀ 0 h0, 0, by simp⟩
      by_cases h1 : a 1 = 0
      · exact ⟨_, update_mem_P a y₀ 1 h1, 1, by simp⟩
      rcases lt_or_gt_of_ne h0 with h0' | h0' <;> rcases lt_or_gt_of_ne h1 with h1' | h1'
      · exact absurd (mul_pos_of_neg_of_neg h0' h1') hs
      · exact ⟨0, zero_mem_P a y₀ 1 0 (by omega) (by omega), 0, rfl⟩
      · exact ⟨0, zero_mem_P a y₀ 0 1 (by omega) (by omega), 0, rfl⟩
      · exact absurd (mul_pos h0' h1') hs
    obtain ⟨y, hy, i, hi⟩ := bad
    rw [← h] at hy
    obtain ⟨t, rfl⟩ := hy
    exact pt_ne ev y₀ h₀ t i hi
  · rintro ⟨hev, hg, hs⟩
    rw [(two_T_iff ev y₀ a h₀ ha hrel).mpr ⟨hev, hg⟩]
    refine le_antisymm (T_sub_P a y₀ h₀) fun y hy => P_sub_T a y₀ y h₀ ?_ hy
    intro i hi
    have hy' := hy
    simp only [PY, Set.mem_ofPred_eq] at hy'
    have hpos0 : ∏ k, y₀ k ^ (a k).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (h₀ k)
    have hneg0 : ∏ k, y₀ k ^ (-a k).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (h₀ k)
    have hboth : (∀ k, 0 < a k) ∨ (∀ k, a k < 0) := by
      rcases lt_trichotomy (a 0) 0 with h0 | h0 | h0 <;>
        rcases lt_trichotomy (a 1) 0 with h1 | h1 | h1
      · right; intro k; fin_cases k <;> assumption
      · simp [h1] at hs
      · nlinarith
      · simp [h0] at hs
      · simp [h0] at hs
      · simp [h0] at hs
      · nlinarith
      · simp [h1] at hs
      · left; intro k; fin_cases k <;> assumption
    rcases hboth with hp | hn
    · have e1 : ∀ z : Fin 2 → ℂ, ∏ k, z k ^ (-a k).toNat = 1 := fun z =>
        Finset.prod_eq_one fun k _ => by rw [show (-a k).toNat = 0 by have := hp k; omega, pow_zero]
      have hz : ∏ k, y k ^ (a k).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hi]; exact zero_pow (by have := hp i; omega))
      rw [e1, e1, hz] at hy'
      exact hpos0 (by simpa using hy'.symm)
    · have e1 : ∀ z : Fin 2 → ℂ, ∏ k, z k ^ (a k).toNat = 1 := fun z =>
        Finset.prod_eq_one fun k _ => by rw [show (a k).toNat = 0 by have := hn k; omega, pow_zero]
      have hz : ∏ k, y k ^ (-a k).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hi]; exact zero_pow (by have := hn i; omega))
      rw [e1, e1, hz] at hy'
      exact hneg0 (by simpa using hy')

theorem one_T_iff (ev y₀ : Fin 1 → ℂ) (a : Fin 1 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = TY a y₀ ↔ (a 0).natAbs = 1 := by
  have ha0 : a 0 ≠ 0 := by
    intro h0
    apply ha
    funext i
    fin_cases i
    exact h0
  have ha0C : (a 0 : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hev0 : ev 0 = 0 := by
    simp only [Fin.sum_univ_one] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left ha0C
  have horb : Set.range (pt ev y₀) = {y₀} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      funext i
      fin_cases i
      simp [pt, hev0]
    · rintro rfl
      refine ⟨0, ?_⟩
      funext i
      simp [pt]
  rw [horb]
  constructor
  · intro h
    by_contra hne
    set ζ : ℂ := Complex.exp (2 * Real.pi * I / (a 0 : ℂ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmC : (1 : ℂ) = (m : ℂ) * (a 0 : ℂ) := by
        rw [div_eq_iff ha0C] at hm
        exact mul_right_cancel₀ hpi (by linear_combination hm)
      have hmZ : (m : ℤ) * a 0 = 1 := by
        have : ((m * a 0 : ℤ) : ℂ) = 1 := by push_cast; exact hmC.symm
        exact Int.cast_eq_one.mp this
      have habs := congrArg Int.natAbs hmZ
      rw [Int.natAbs_mul, Int.natAbs_one] at habs
      exact hne (Nat.eq_one_of_mul_eq_one_left habs)
    have hζ_pow : ζ ^ a 0 = 1 := by
      simp only [ζ]
      rw [← Complex.exp_int_mul, mul_div_cancel₀ _ ha0C, Complex.exp_two_pi_mul_I]
    let y : Fin 1 → ℂ := fun _ => ζ * y₀ 0
    have hyT : y ∈ TY a y₀ := by
      refine ⟨fun i => mul_ne_zero (Complex.exp_ne_zero _) (h₀ 0), ?_⟩
      simp only [Fin.prod_univ_one, y, mul_zpow, hζ_pow, one_mul]
    rw [← h, Set.mem_singleton_iff] at hyT
    have hy0 := congrFun hyT 0
    simp only [y] at hy0
    exact hζ_ne ((mul_eq_right₀ (h₀ 0)).mp hy0)
  · intro habs
    ext y
    simp only [Set.mem_singleton_iff, TY, Set.mem_ofPred_eq, Fin.prod_univ_one]
    constructor
    · rintro rfl
      exact ⟨h₀, rfl⟩
    · rintro ⟨hy, heq⟩
      have hcases : a 0 = 1 ∨ a 0 = -1 := by omega
      funext i
      rw [Fin.eq_zero i]
      rcases hcases with h1 | h1
      · simpa [h1] using heq
      · simp only [h1, _root_.zpow_neg_one] at heq
        exact inv_injective heq

theorem one_P_iff (ev y₀ : Fin 1 → ℂ) (a : Fin 1 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = PY a y₀ ↔ (a 0).natAbs = 1 := by
  have ha0 : a 0 ≠ 0 := by
    intro h0
    apply ha
    funext i
    fin_cases i
    exact h0
  have hPT : PY a y₀ = TY a y₀ := by
    apply Set.Subset.antisymm _ (T_sub_P a y₀ h₀)
    intro y hy
    refine P_sub_T a y₀ y h₀ (fun i => ?_) hy
    rw [Fin.eq_zero i]
    intro hy0
    have hy' := hy
    simp only [PY, Set.mem_ofPred_eq, Fin.prod_univ_one] at hy'
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · have h1 : (a 0).toNat = 0 := by omega
      have h2 : (-a 0).toNat ≠ 0 := by omega
      rw [h1, pow_zero, pow_zero, one_mul, one_mul, hy0, zero_pow h2] at hy'
      exact pow_ne_zero _ (h₀ 0) hy'
    · have h1 : (-a 0).toNat = 0 := by omega
      have h2 : (a 0).toNat ≠ 0 := by omega
      rw [h1, pow_zero, pow_zero, mul_one, mul_one, hy0, zero_pow h2] at hy'
      exact pow_ne_zero _ (h₀ 0) hy'.symm
  rw [hPT]
  exact one_T_iff ev y₀ a h₀ ha hrel

theorem flow {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) (ev x₀ : Fin n → ℂ)
    (t : ℂ) :
    V⁻¹ *ᵥ (NormedSpace.exp (t • (V * diagonal ev * V⁻¹)) *ᵥ x₀) = pt ev (V⁻¹ *ᵥ x₀) t := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hd : diagonal (fun i => t * ev i) = t • diagonal ev := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have e1 : t • (V * diagonal ev * V⁻¹) = V * diagonal (fun i => t * ev i) * V⁻¹ := by
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [e1, Matrix.exp_conj _ _ hV, Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  funext i
  simp [pt, Matrix.mulVec_diagonal]

theorem f_surj {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) :
    Function.Surjective fun x => V⁻¹ *ᵥ x := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  intro y
  refine ⟨V *ᵥ y, ?_⟩
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem f_inj {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) :
    Function.Injective fun x => V⁻¹ *ᵥ x := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  intro x y h
  have := congrArg (fun z => V *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] using this

theorem transfer {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) (ev x₀ : Fin n → ℂ) :
    orbit (V * diagonal ev * V⁻¹) x₀ =
      (fun x => V⁻¹ *ᵥ x) ⁻¹' Set.range (pt ev (V⁻¹ *ᵥ x₀)) := by
  ext x
  simp only [orbit, Set.mem_range, Set.mem_preimage]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (flow V hV ev x₀ t).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, f_inj V hV (by simp only; rw [flow V hV ev x₀ t, ht])⟩

theorem torus_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x₀ : Fin n → ℂ) :
    torusLevel W a x₀ = (fun x => W *ᵥ x) ⁻¹' TY a (W *ᵥ x₀) := rfl

theorem poly_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x₀ : Fin n → ℂ) :
    polyLevel W a x₀ = (fun x => W *ᵥ x) ⁻¹' PY a (W *ᵥ x₀) := rfl

theorem allTorus_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ev x₀ : Fin n → ℂ) :
    allTorusLevel W ev x₀ = (fun x => W *ᵥ x) ⁻¹' ATY ev (W *ᵥ x₀) := rfl

theorem allPoly_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ev x₀ : Fin n → ℂ) :
    allPolyLevel W ev x₀ = (fun x => W *ᵥ x) ⁻¹' APY ev (W *ᵥ x₀) := rfl

-- Part B: Linear change of variables on polynomials and Zariski sets

noncomputable def linSubst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j) p

theorem eval_linSubst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (linSubst M p) = MvPolynomial.eval (M *ᵥ z) p := by
  rw [linSubst, ← MvPolynomial.eval_assoc]
  have h : (MvPolynomial.eval z ∘ fun i => ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j) =
      M *ᵥ z := by
    funext i
    simp [Function.comp, Matrix.mulVec, dotProduct]
  rw [h]

theorem zariskiClosure_preimage {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V)
    (S : Set (Fin n → ℂ)) :
    zariskiClosure ((fun x => V⁻¹ *ᵥ x) ⁻¹' S) =
      (fun x => V⁻¹ *ᵥ x) ⁻¹' zariskiClosure S := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  ext x
  simp only [zariskiClosure, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hx q hq
    have h1 := hx (linSubst V⁻¹ q) (fun y hy => by
      rw [eval_linSubst]
      exact hq _ hy)
    rwa [eval_linSubst] at h1
  · intro hx p hp
    have h1 := hx (linSubst V p) (fun y hy => by
      rw [eval_linSubst]
      apply hp (V *ᵥ y)
      show V⁻¹ *ᵥ (V *ᵥ y) ∈ S
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec])
    rw [eval_linSubst, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec] at h1
    exact h1

theorem isAlgebraicSet_iff_eq_zariskiClosure {n : ℕ} (S : Set (Fin n → ℂ)) :
    IsAlgebraicSet S ↔ S = zariskiClosure S := by
  constructor
  · rintro ⟨F, rfl⟩
    ext x
    simp only [zariskiClosure, Set.mem_ofPred_eq]
    constructor
    · intro hx p hp; exact hp x hx
    · intro hx p hp; exact hx p (fun y hy => hy p hp)
  · intro h
    refine ⟨{p | ∀ y ∈ S, MvPolynomial.eval y p = 0}, ?_⟩
    exact h

theorem isAlgebraicSet_preimage {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V)
    (S : Set (Fin n → ℂ)) :
    IsAlgebraicSet ((fun x => V⁻¹ *ᵥ x) ⁻¹' S) ↔ IsAlgebraicSet S := by
  rw [isAlgebraicSet_iff_eq_zariskiClosure, isAlgebraicSet_iff_eq_zariskiClosure,
    zariskiClosure_preimage V hV S]
  exact (Set.preimage_injective.mpr (f_surj V hV)).eq_iff

theorem isQuasiAffine_preimage {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V)
    (S : Set (Fin n → ℂ)) :
    IsQuasiAffine ((fun x => V⁻¹ *ᵥ x) ⁻¹' S) ↔ IsQuasiAffine S := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  constructor
  · rintro ⟨F, G, hFG⟩
    refine ⟨linSubst V '' F, linSubst V '' G, ?_⟩
    ext y
    have hy := congrArg (fun T => V *ᵥ y ∈ T) hFG
    simp only [Set.mem_preimage, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Set.mem_sdiff, Set.mem_ofPred_eq] at hy
    rw [hy]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, eval_linSubst]
  · rintro ⟨F, G, hFG⟩
    refine ⟨linSubst V⁻¹ '' F, linSubst V⁻¹ '' G, ?_⟩
    ext x
    have hx := congrArg (fun T => V⁻¹ *ᵥ x ∈ T) hFG
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq] at hx ⊢
    rw [hx]
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      eval_linSubst]

-- Part C: Linear independence of complex exponentials and Zariski closure = APY

theorem exp_ne_one_of_norm_lt_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Complex.exp z ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hm; exact hz0 hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast h1
  have hnorm : ‖z‖ = |(m : ℝ)| * (2 * Real.pi) := by
    rw [hm]
    simp [abs_of_pos Real.pi_pos]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

theorem exp_lin_indep : ∀ (s : Finset ℂ) (c : ℂ → ℂ),
    (∀ t : ℂ, ∑ μ ∈ s, c μ * Complex.exp (μ * t) = 0) →
    ∀ μ ∈ s, c μ = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ h; exact absurd h (Finset.notMem_empty _)
  | @insert μ₀ s' hmem ih =>
    intro c hc
    set denom : ℝ := 1 + ∑ ν ∈ s', ‖ν - μ₀‖
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ ∑ ν ∈ s', ‖ν - μ₀‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    set r : ℝ := 1 / denom
    have hr_pos : 0 < r := one_div_pos.mpr hdenom_pos
    have hsub : ∀ t : ℂ,
        ∑ μ ∈ s', (c μ * (Complex.exp (μ * (r : ℂ)) - Complex.exp (μ₀ * (r : ℂ)))) *
          Complex.exp (μ * t) = 0 := by
      intro t
      have h1 := hc (t + (r : ℂ))
      have h2 := hc t
      rw [Finset.sum_insert hmem] at h1 h2
      have h3 : (c μ₀ * Complex.exp (μ₀ * (t + (r : ℂ))) +
          ∑ μ ∈ s', c μ * Complex.exp (μ * (t + (r : ℂ)))) -
          Complex.exp (μ₀ * (r : ℂ)) * (c μ₀ * Complex.exp (μ₀ * t) +
          ∑ μ ∈ s', c μ * Complex.exp (μ * t)) = 0 := by
        rw [h1, h2, mul_zero, sub_zero]
      have hcancel : c μ₀ * Complex.exp (μ₀ * (t + (r : ℂ))) =
          Complex.exp (μ₀ * (r : ℂ)) * (c μ₀ * Complex.exp (μ₀ * t)) := by
        rw [mul_add, Complex.exp_add]; ring
      rw [mul_add (Complex.exp (μ₀ * (r : ℂ))), ← hcancel, add_sub_add_left_eq_sub,
        Finset.mul_sum, ← Finset.sum_sub_distrib] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [mul_add, Complex.exp_add]
      ring
    have hs' : ∀ μ ∈ s', c μ = 0 := by
      intro μ hμ
      have hprod := ih (fun ν => c ν * (Complex.exp (ν * (r : ℂ)) - Complex.exp (μ₀ * (r : ℂ))))
        hsub μ hμ
      have hne : Complex.exp (μ * (r : ℂ)) - Complex.exp (μ₀ * (r : ℂ)) ≠ 0 := by
        intro heq
        have h1 : Complex.exp ((μ - μ₀) * (r : ℂ)) = 1 := by
          have h2 : Complex.exp (μ * (r : ℂ)) = Complex.exp (μ₀ * (r : ℂ)) :=
            sub_eq_zero.mp heq
          rw [sub_mul, Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
        have hμne : μ - μ₀ ≠ 0 := sub_ne_zero.mpr (fun h => hmem (h ▸ hμ))
        have hz0 : (μ - μ₀) * (r : ℂ) ≠ 0 :=
          mul_ne_zero hμne (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        have hz1 : ‖(μ - μ₀) * (r : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          have hle : ‖μ - μ₀‖ ≤ ∑ ν ∈ s', ‖ν - μ₀‖ :=
            Finset.single_le_sum (f := fun ν => ‖ν - μ₀‖) (fun _ _ => norm_nonneg _) hμ
          rw [show ‖μ - μ₀‖ * r = ‖μ - μ₀‖ / denom by simp [r, div_eq_mul_inv]]
          rw [div_lt_one hdenom_pos]
          linarith
        exact exp_ne_one_of_norm_lt_one hz0 hz1 h1
      exact (mul_eq_zero.mp hprod).resolve_right hne
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ'
    · have h0 := hc 0
      rw [Finset.sum_insert hmem] at h0
      have hsum0 : ∑ ν ∈ s', c ν * Complex.exp (ν * 0) = 0 :=
        Finset.sum_eq_zero fun ν hν => by rw [hs' ν hν, zero_mul]
      rw [hsum0, add_zero, mul_zero, Complex.exp_zero, mul_one] at h0
      exact h0
    · exact hs' μ hμ'

theorem pt_mem_APY {n : ℕ} (ev y₀ : Fin n → ℂ) (t : ℂ) : pt ev y₀ t ∈ APY ev y₀ := by
  refine ⟨fun i hi => by simp [pt, hi], fun a _ hrel => ?_⟩
  have h1 : ∀ e : Fin n → ℕ,
      ∏ i, (pt ev y₀ t i) ^ e i =
        Complex.exp (∑ i, (e i : ℂ) * (t * ev i)) * ∏ i, y₀ i ^ e i := by
    intro e
    rw [Complex.exp_sum]
    simp only [pt, mul_pow, Finset.prod_mul_distrib, Complex.exp_nat_mul]
  rw [h1 (fun i => (a i).toNat), h1 (fun i => (-a i).toNat)]
  have hexp : ∑ i, (((a i).toNat : ℂ) * (t * ev i)) =
      ∑ i, (((-a i).toNat : ℂ) * (t * ev i)) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hterm : ∀ i, (((a i).toNat : ℂ) * (t * ev i) - ((-a i).toNat : ℂ) * (t * ev i)) =
        t * ((a i : ℂ) * ev i) := by
      intro i
      have hi : ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) = a i := by omega
      have hiC : ((a i).toNat : ℂ) - ((-a i).toNat : ℂ) = (a i : ℂ) := by exact_mod_cast hi
      linear_combination (t * ev i) * hiC
    simp_rw [hterm, ← Finset.mul_sum, hrel, mul_zero]
  rw [hexp]
  ring

theorem zariskiClosure_pt_eq_APY {n : ℕ} (ev y₀ : Fin n → ℂ) :
    zariskiClosure (Set.range (pt ev y₀)) = APY ev y₀ := by
  classical
  apply Set.Subset.antisymm
  · intro y hy
    refine ⟨fun i hi => ?_, fun a ha hrel => ?_⟩
    · have h0 := hy (MvPolynomial.X i) (by
        rintro _ ⟨t, rfl⟩
        simp [pt, hi])
      simpa using h0
    · let p : MvPolynomial (Fin n) ℂ :=
        (∏ i, MvPolynomial.X i ^ (a i).toNat) * MvPolynomial.C (∏ i, y₀ i ^ (-a i).toNat) -
        MvPolynomial.C (∏ i, y₀ i ^ (a i).toNat) * (∏ i, MvPolynomial.X i ^ (-a i).toNat)
      have hp : ∀ z ∈ Set.range (pt ev y₀), MvPolynomial.eval z p = 0 := by
        rintro _ ⟨t, rfl⟩
        have hmem := (pt_mem_APY ev y₀ t).2 a ha hrel
        simp only [p, map_sub, map_mul, map_prod, map_pow, MvPolynomial.eval_X,
          MvPolynomial.eval_C]
        exact sub_eq_zero.mpr hmem
      have hy0 := hy p hp
      simp only [p, map_sub, map_mul, map_prod, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C] at hy0
      exact sub_eq_zero.mp hy0
  · intro y hy p hp
    set S : Finset (Fin n →₀ ℕ) := p.support.filter (fun m => ∀ i, y₀ i = 0 → m i = 0)
    have eval_eq_S : ∀ z : Fin n → ℂ, (∀ i, y₀ i = 0 → z i = 0) →
        MvPolynomial.eval z p = ∑ m ∈ S, p.coeff m * ∏ i, z i ^ m i := by
      intro z hz
      rw [MvPolynomial.eval_eq']
      have hsub : S ⊆ p.support := Finset.filter_subset _ p.support
      symm
      refine Finset.sum_subset hsub fun m hm hnotS => ?_
      have : ∃ i, y₀ i = 0 ∧ m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnotS (Finset.mem_filter.mpr ⟨hm, hall⟩)
      obtain ⟨i, hi0, hmi⟩ := this
      have hprod0 : ∏ j, z j ^ m j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz i hi0, zero_pow hmi])
      rw [hprod0, mul_zero]
    let freq : (Fin n →₀ ℕ) → ℂ := fun m => ∑ i, (m i : ℂ) * ev i
    set T : Finset ℂ := S.image freq
    have hfiber_zero : ∀ μ ∈ T,
        ∑ m ∈ S.filter (fun m => freq m = μ), p.coeff m * ∏ i, y₀ i ^ m i = 0 := by
      apply exp_lin_indep T
      intro t
      have ht : MvPolynomial.eval (pt ev y₀ t) p = 0 := hp _ ⟨t, rfl⟩
      rw [eval_eq_S (pt ev y₀ t) (fun i hi => by simp [pt, hi])] at ht
      rw [← ht]
      rw [← Finset.sum_fiberwise_of_maps_to (g := freq)
        (fun m hm => Finset.mem_image_of_mem freq hm)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hfm : freq m = μ := (Finset.mem_filter.mp hm).2
      have hprod : ∏ i, (pt ev y₀ t i) ^ m i =
          (∏ i, y₀ i ^ m i) * Complex.exp (μ * t) := by
        rw [← hfm]
        simp only [pt, freq, mul_pow, Finset.prod_mul_distrib, Finset.sum_mul,
          Complex.exp_sum]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      rw [hprod, mul_assoc]
    rw [eval_eq_S y hy.1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := freq)
      (fun m hm => Finset.mem_image_of_mem freq hm)]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    obtain ⟨m₀, hm₀S, hm₀f⟩ := Finset.mem_image.mp hμ
    have hy₀m₀ : ∏ i, y₀ i ^ m₀ i ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : y₀ i = 0
      · rw [(Finset.mem_filter.mp hm₀S).2 i hi, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ hi
    have hmul : (∑ m ∈ S.filter (fun m => freq m = μ), p.coeff m * ∏ i, y i ^ m i) *
        (∏ i, y₀ i ^ m₀ i) = 0 := by
      have hswap : ∀ m ∈ S.filter (fun m => freq m = μ),
          (∏ i, y i ^ m i) * (∏ i, y₀ i ^ m₀ i) =
            (∏ i, y₀ i ^ m i) * (∏ i, y i ^ m₀ i) := by
        intro m hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have hmf : freq m = μ := (Finset.mem_filter.mp hm).2
        let a : Fin n → ℤ := fun i => (m i : ℤ) - (m₀ i : ℤ)
        have ha_supp : ∀ i, y₀ i = 0 → a i = 0 := by
          intro i hi
          have h1 := (Finset.mem_filter.mp hmS).2 i hi
          have h2 := (Finset.mem_filter.mp hm₀S).2 i hi
          simp [a, h1, h2]
        have ha_rel : ∑ i, (a i : ℂ) * ev i = 0 := by
          have : ∑ i, (a i : ℂ) * ev i = freq m - freq m₀ := by
            simp only [a, freq, Int.cast_sub, Int.cast_natCast, sub_mul,
              Finset.sum_sub_distrib]
          rw [this, hmf, hm₀f, sub_self]
        have hapy := hy.2 a ha_supp ha_rel
        let c : Fin n → ℕ := fun i => min (m i) (m₀ i)
        have hm_split : ∀ z : Fin n → ℂ,
            ∏ i, z i ^ m i = (∏ i, z i ^ c i) * ∏ i, z i ^ (a i).toNat := by
          intro z
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add]
          congr 1
          simp only [c, a]
          omega
        have hm₀_split : ∀ z : Fin n → ℂ,
            ∏ i, z i ^ m₀ i = (∏ i, z i ^ c i) * ∏ i, z i ^ (-a i).toNat := by
          intro z
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add]
          congr 1
          simp only [c, a]
          omega
        rw [hm_split y, hm₀_split y₀, hm_split y₀, hm₀_split y]
        linear_combination (∏ i, y i ^ c i) * (∏ i, y₀ i ^ c i) * hapy
      calc
        (∑ m ∈ S.filter (fun m => freq m = μ), p.coeff m * ∏ i, y i ^ m i) *
            (∏ i, y₀ i ^ m₀ i)
          = ∑ m ∈ S.filter (fun m => freq m = μ),
              p.coeff m * ((∏ i, y i ^ m i) * (∏ i, y₀ i ^ m₀ i)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
        _ = ∑ m ∈ S.filter (fun m => freq m = μ),
              p.coeff m * ((∏ i, y₀ i ^ m i) * (∏ i, y i ^ m₀ i)) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hswap m hm]
        _ = (∑ m ∈ S.filter (fun m => freq m = μ), p.coeff m * ∏ i, y₀ i ^ m i) *
              (∏ i, y i ^ m₀ i) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
        _ = 0 := by rw [hfiber_zero μ hμ, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_right hy₀m₀

-- Part D: Quasi-affine and ATY characterization

theorem finset_bezout {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    ∃ (b : α → ℤ) (d : ℕ), (∀ i ∈ s, (d : ℤ) ∣ f i) ∧ ∑ i ∈ s, b i * f i = (d : ℤ) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  | @insert a s hmem ih =>
    obtain ⟨b', d', hd', hsum'⟩ := ih
    set d := Int.gcd (f a) (d' : ℤ)
    set u := Int.gcdA (f a) (d' : ℤ)
    set v := Int.gcdB (f a) (d' : ℤ)
    have hB : (d : ℤ) = f a * u + (d' : ℤ) * v := Int.gcd_eq_gcd_ab (f a) (d' : ℤ)
    refine ⟨fun i => if i = a then u else v * b' i, d, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Int.gcd_dvd_left (f i) (d' : ℤ)
      · exact dvd_trans (Int.gcd_dvd_right (f a) (d' : ℤ)) (hd' i hi')
    · rw [Finset.sum_insert hmem]
      simp only [ite_true]
      have hrest : ∑ i ∈ s, (if i = a then u else v * b' i) * f i = v * ∑ i ∈ s, b' i * f i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => hmem (h ▸ hi)
        simp [hne, mul_assoc]
      rw [hrest, hsum']
      linarith

theorem orb_sub_ATY {n : ℕ} (ev y₀ : Fin n → ℂ) : Set.range (pt ev y₀) ⊆ ATY ev y₀ := by
  rintro _ ⟨t, rfl⟩
  refine ⟨fun i => by simp [pt, Complex.exp_ne_zero], fun a _ hrel => ?_⟩
  dsimp only [pt]
  rw [prod_exp_mul]
  have hsum : ∑ i, (a i : ℂ) * (t * ev i) = 0 := by
    have : ∑ i, (a i : ℂ) * (t * ev i) = t * ∑ i, (a i : ℂ) * ev i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrel, mul_zero]
  rw [hsum, Complex.exp_zero, one_mul]

theorem ATY_eq_APY_diff {n : ℕ} (ev y₀ : Fin n → ℂ) :
    ATY ev y₀ = APY ev y₀ \
      {y | MvPolynomial.eval y (∏ i ∈ Finset.univ.filter (fun i => y₀ i ≠ 0),
        MvPolynomial.X i) = 0} := by
  classical
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, map_prod, MvPolynomial.eval_X,
    Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  constructor
  · intro hy
    refine ⟨⟨fun i hi => (hy.1 i).mpr hi, fun a ha hrel => ?_⟩, fun i hi => mt (hy.1 i).mp hi⟩
    have hEq := hy.2 a ha hrel
    have hden1 : ∏ i, y i ^ (-a i).toNat ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : y₀ i = 0
      · rw [ha i hi]; simp
      · exact pow_ne_zero _ (mt (hy.1 i).mp hi)
    have hden2 : ∏ i, y₀ i ^ (-a i).toNat ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : y₀ i = 0
      · rw [ha i hi]; simp
      · exact pow_ne_zero _ hi
    rw [prod_split, prod_split, div_eq_div_iff hden1 hden2] at hEq
    linear_combination hEq
  · rintro ⟨hy, hne⟩
    have hiff : ∀ i, y i = 0 ↔ y₀ i = 0 := fun i =>
      ⟨fun h => by_contra fun h0 => hne i h0 h, hy.1 i⟩
    refine ⟨hiff, fun a ha hrel => ?_⟩
    have hEq := hy.2 a ha hrel
    have hden1 : ∏ i, y i ^ (-a i).toNat ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : y₀ i = 0
      · rw [ha i hi]; simp
      · exact pow_ne_zero _ (hne i hi)
    have hden2 : ∏ i, y₀ i ^ (-a i).toNat ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : y₀ i = 0
      · rw [ha i hi]; simp
      · exact pow_ne_zero _ hi
    rw [prod_split, prod_split, div_eq_div_iff hden1 hden2]
    linear_combination hEq

theorem comm_imp_eq_ATY {n : ℕ} (ev y₀ : Fin n → ℂ) (hcomm : ActiveCommensurable ev y₀) :
    Set.range (pt ev y₀) = ATY ev y₀ := by
  classical
  apply Set.Subset.antisymm (orb_sub_ATY ev y₀)
  by_cases hall0 : ∀ i, y₀ i ≠ 0 → ev i = 0
  · intro y hy
    refine ⟨0, ?_⟩
    funext j
    simp only [pt, zero_mul, Complex.exp_zero, one_mul]
    by_cases hj : y₀ j = 0
    · rw [hj, (hy.1 j).mpr hj]
    · let e : Fin n → ℤ := Pi.single j 1
      have hsingle := hy.2 e (fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [e, hij]) (by
        rw [Finset.sum_eq_single j]
        · simp [e, hall0 j hj]
        · intro i _ hij; simp [e, hij]
        · intro h; exact absurd (Finset.mem_univ j) h)
      have hprod : ∀ z : Fin n → ℂ, ∏ i, z i ^ e i = z j := fun z => by
        rw [Finset.prod_eq_single j]
        · simp [e]
        · intro i _ hij; simp [e, hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hprod y, hprod y₀] at hsingle
      exact hsingle.symm
  · push Not at hall0
    obtain ⟨i₀, hi₀, hevi₀⟩ := hall0
    obtain ⟨ω, k, hk⟩ := hcomm
    have hω0 : ω ≠ 0 := by
      intro h0
      have := hk i₀ hi₀
      rw [h0, mul_zero] at this
      exact hevi₀ this
    have hki₀ : k i₀ ≠ 0 := by
      intro h0
      have := hk i₀ hi₀
      rw [h0, Int.cast_zero, zero_mul] at this
      exact hevi₀ this
    set I : Finset (Fin n) := Finset.univ.filter (fun i => y₀ i ≠ 0)
    obtain ⟨b, d, hd_dvd, hbez⟩ := finset_bezout I k
    have hd0 : d ≠ 0 := by
      intro h0
      have := hd_dvd i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
      rw [h0, Int.natCast_zero, zero_dvd_iff] at this
      exact hki₀ this
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    let k' : Fin n → ℤ := fun i => k i / (d : ℤ)
    set ω' : ℂ := (d : ℂ) * ω
    have hω'0 : ω' ≠ 0 := mul_ne_zero hdC hω0
    have hk'_mul : ∀ i ∈ I, (d : ℤ) * k' i = k i := fun i hi =>
      Int.mul_ediv_cancel' (hd_dvd i hi)
    have hev' : ∀ i ∈ I, ev i = (k' i : ℂ) * ω' := by
      intro i hi
      have h1 := hk i (Finset.mem_filter.mp hi).2
      have h2 : (k i : ℂ) = (d : ℂ) * (k' i : ℂ) := by exact_mod_cast (hk'_mul i hi).symm
      rw [h1, h2]
      simp only [ω']
      ring
    have hbez' : ∑ i ∈ I, b i * k' i = 1 := by
      have h1 : (d : ℤ) * ∑ i ∈ I, b i * k' i = (d : ℤ) * 1 := by
        rw [Finset.mul_sum, mul_one]
        calc
          ∑ i ∈ I, (d : ℤ) * (b i * k' i) = ∑ i ∈ I, b i * ((d : ℤ) * k' i) :=
            Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ i ∈ I, b i * k i :=
            Finset.sum_congr rfl fun i hi => by rw [hk'_mul i hi]
          _ = (d : ℤ) := hbez
      exact mul_left_cancel₀ hdZ h1
    intro y hy
    set z : ℂ := ∏ i ∈ I, (y i / y₀ i) ^ (b i)
    have hz0 : z ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hy₀i : y₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hyi : y i ≠ 0 := mt (hy.1 i).mp hy₀i
      exact zpow_ne_zero _ (div_ne_zero hyi hy₀i)
    refine ⟨Complex.log z / ω', ?_⟩
    funext j
    by_cases hj : j ∈ I
    · have hy₀j : y₀ j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hyj : y j ≠ 0 := mt (hy.1 j).mp hy₀j
      let a : Fin n → ℤ := fun i => if i ∈ I then b i * k' j - (if i = j then 1 else 0) else 0
      have ha_supp : ∀ i, y₀ i = 0 → a i = 0 := by
        intro i hi
        have hni : i ∉ I := by simp [I, hi]
        simp [a, hni]
      have ha_rel : ∑ i, (a i : ℂ) * ev i = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · have hstep : ∑ i ∈ I, (a i : ℂ) * ev i =
              ∑ i ∈ I, ((b i : ℂ) * (k' j : ℂ) - (if i = j then (1 : ℂ) else 0)) *
                ((k' i : ℂ) * ω') := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hev' i hi]
            simp only [a, hi, ite_true]
            split_ifs <;> push_cast <;> ring
          rw [hstep]
          have hsplit : ∑ i ∈ I, ((b i : ℂ) * (k' j : ℂ) - (if i = j then (1 : ℂ) else 0)) *
              ((k' i : ℂ) * ω') =
              (k' j : ℂ) * ω' * (∑ i ∈ I, (b i : ℂ) * (k' i : ℂ)) -
              ∑ i ∈ I, (if i = j then (1 : ℂ) else 0) * ((k' i : ℂ) * ω') := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hsplit]
          have hbezC : ∑ i ∈ I, (b i : ℂ) * (k' i : ℂ) = 1 := by exact_mod_cast hbez'
          have hite : ∑ i ∈ I, (if i = j then (1 : ℂ) else 0) * ((k' i : ℂ) * ω') =
              (k' j : ℂ) * ω' := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact absurd hj h
          rw [hbezC, mul_one, hite, sub_self]
        · intro i _ hni
          simp [a, hni]
      have hmono := hy.2 a ha_supp ha_rel
      have hratio : ∏ i ∈ I, (y i / y₀ i) ^ a i = 1 := by
        have hden : ∏ i, y₀ i ^ a i ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          by_cases hi : y₀ i = 0
          · rw [ha_supp i hi, zpow_zero]; exact one_ne_zero
          · exact zpow_ne_zero _ hi
        have hdiv : ∏ i, (y i / y₀ i) ^ a i = 1 := by
          simp_rw [div_zpow, Finset.prod_div_distrib, hmono, div_self hden]
        rw [← hdiv]
        refine Finset.prod_subset (Finset.subset_univ I) ?_
        intro i _ hni
        simp [a, hni]
      have hcalc : ∏ i ∈ I, (y i / y₀ i) ^ a i = z ^ k' j * (y j / y₀ j) ^ (-1 : ℤ) := by
        have h1 : ∀ i ∈ I, (y i / y₀ i) ^ a i =
            ((y i / y₀ i) ^ b i) ^ k' j *
              (if i = j then (y i / y₀ i) ^ (-1 : ℤ) else 1) := by
          intro i hi
          simp only [a, hi, ite_true]
          have hnz : y i / y₀ i ≠ 0 :=
            div_ne_zero (mt (hy.1 i).mp (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hi).2
          split_ifs with hij
          · rw [sub_eq_add_neg, zpow_add₀ hnz, _root_.zpow_mul]
          · rw [sub_zero, mul_one, _root_.zpow_mul]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Finset.prod_zpow]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd hj h
      rw [hcalc] at hratio
      have hpow : z ^ k' j = y j / y₀ j := by
        have hnz : y j / y₀ j ≠ 0 := div_ne_zero hyj hy₀j
        rw [_root_.zpow_neg_one] at hratio
        have h2 := congrArg (fun w => w * (y j / y₀ j)) hratio
        simp only [one_mul, mul_assoc, inv_mul_cancel₀ hnz, mul_one] at h2
        exact h2
      simp only [pt]
      rw [hev' j hj]
      have hexp : Complex.exp (Complex.log z / ω' * ((k' j : ℂ) * ω')) = z ^ k' j := by
        have harg : Complex.log z / ω' * ((k' j : ℂ) * ω') = (k' j : ℂ) * Complex.log z := by
          field_simp [hω'0]
        rw [harg, Complex.exp_int_mul, Complex.exp_log hz0]
      rw [hexp, hpow, div_mul_cancel₀ _ hy₀j]
    · have hy₀j : y₀ j = 0 := by
        by_contra h
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [pt, hy₀j, (hy.1 j).mpr hy₀j]

theorem eq_ATY_imp_quasiAffine {n : ℕ} (ev y₀ : Fin n → ℂ)
    (h : Set.range (pt ev y₀) = ATY ev y₀) :
    IsQuasiAffine (Set.range (pt ev y₀)) := by
  classical
  set I : Finset (Fin n) := Finset.univ.filter (fun i => y₀ i ≠ 0)
  refine ⟨{p | ∀ y ∈ Set.range (pt ev y₀), MvPolynomial.eval y p = 0},
    {∏ i ∈ I, MvPolynomial.X i}, ?_⟩
  have h2 : {x | ∀ p ∈ {p | ∀ y ∈ Set.range (pt ev y₀), MvPolynomial.eval y p = 0},
      MvPolynomial.eval x p = 0} = APY ev y₀ := zariskiClosure_pt_eq_APY ev y₀
  rw [h2]
  have h3 : {x | ∀ q ∈ ({∏ i ∈ I, MvPolynomial.X i} : Set (MvPolynomial (Fin n) ℂ)),
      MvPolynomial.eval x q = 0} =
      {y | MvPolynomial.eval y (∏ i ∈ I, MvPolynomial.X i) = 0} := by
    ext y; simp
  rw [h3, h]
  exact ATY_eq_APY_diff ev y₀

theorem not_comm_exists_dir {n : ℕ} (ev y₀ : Fin n → ℂ) (hnc : ¬ ActiveCommensurable ev y₀) :
    ∃ (i₀ i₁ : Fin n) (r : Fin n → ℝ),
      y₀ i₀ ≠ 0 ∧ y₀ i₁ ≠ 0 ∧ ev i₀ ≠ 0 ∧ r i₀ = 0 ∧ r i₁ = 1 ∧
      ∀ a : Fin n → ℤ, (∀ i, y₀ i = 0 → a i = 0) →
        ∑ i, (a i : ℂ) * ev i = 0 → ∑ i, (a i : ℝ) * r i = 0 := by
  classical
  have hi₀_ex : ∃ i₀, y₀ i₀ ≠ 0 ∧ ev i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnc ⟨0, 0, fun i hi => by simp [hall i hi]⟩
  obtain ⟨i₀, hy₀i₀, hevi₀⟩ := hi₀_ex
  have hi₁_ex : ∃ i₁, y₀ i₁ ≠ 0 ∧ ∀ q : ℚ, ev i₁ ≠ (q : ℂ) * ev i₀ := by
    by_contra hall
    push Not at hall
    let q : Fin n → ℚ := fun i => if h : y₀ i ≠ 0 then Classical.choose (hall i h) else 0
    have hq : ∀ i, y₀ i ≠ 0 → ev i = (q i : ℂ) * ev i₀ := fun i hi => by
      dsimp only [q]
      rw [dif_pos hi]
      exact Classical.choose_spec (hall i hi)
    set D : ℕ := ∏ i : Fin n, (q i).den
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_nz
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD0
    refine hnc ⟨ev i₀ / (D : ℂ), fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ), ?_⟩
    intro i hi
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : ((q i).den : ℂ) * ((((D / (q i).den : ℕ) : ℤ) : ℂ)) = (D : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hdenC : ((q i).den : ℂ) ≠ 0 := by exact_mod_cast (q i).den_nz
    have hdiv : ((((D / (q i).den : ℕ) : ℤ) : ℂ)) = (D : ℂ) / ((q i).den : ℂ) := by
      rw [eq_div_iff hdenC, mul_comm, hmul]
    rw [hq i hi, Rat.cast_def, Int.cast_mul, hdiv]
    field_simp [hdenC, hDC]
  obtain ⟨i₁, hy₀i₁, hnotq⟩ := hi₁_ex
  set p : Submodule ℚ ℂ := Submodule.span ℚ {ev i₀}
  have hnotmem : ev i₁ ∉ p := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hq' : (q : ℂ) * ev i₀ = ev i₁ := by
      simpa [Rat.smul_def] using hq
    exact hnotq q hq'.symm
  obtain ⟨φ, hφ0, hφ1⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) hnotmem (1 : ℚ)
  have hφi₀ : φ (ev i₀) = 0 := by
    have hmem : ev i₀ ∈ p := Submodule.subset_span (Set.mem_singleton _)
    have h0 := LinearMap.congr_fun hφ0 ⟨ev i₀, hmem⟩
    simpa using h0
  refine ⟨i₀, i₁, fun i => (φ (ev i) : ℝ), hy₀i₀, hy₀i₁, hevi₀, ?_, ?_, ?_⟩
  · simp [hφi₀]
  · simp [hφ1]
  · intro a _ hrel
    have hsumQ : ∑ i, (a i : ℚ) • ev i = 0 := by
      have : ∑ i, (a i : ℚ) • ev i = ∑ i, (a i : ℂ) * ev i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.smul_def]
        push_cast
        rfl
      rw [this, hrel]
    have hφsum : ∑ i, (a i : ℚ) * φ (ev i) = 0 := by
      have := congrArg φ hsumQ
      rw [map_sum, map_zero] at this
      simpa [map_smul, smul_eq_mul] using this
    have hR := congrArg (Rat.cast (K := ℝ)) hφsum
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hR

theorem squash_inj {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (fun u : ℝ => (ε / 2) * (u / (1 + |u|))) := by
  intro u v h
  have h1 : u / (1 + |u|) = v / (1 + |v|) := mul_left_cancel₀ (by linarith) h
  have hu : 0 < 1 + |u| := by linarith [abs_nonneg u]
  have hv : 0 < 1 + |v| := by linarith [abs_nonneg v]
  have h2 : u * (1 + |v|) = v * (1 + |u|) := (div_eq_div_iff hu.ne' hv.ne').mp h1
  rcases le_or_gt 0 u with hu0 | hu0 <;> rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hu0, abs_of_nonneg hv0] at h2; nlinarith
  · rw [abs_of_nonneg hu0, abs_of_neg hv0] at h2; nlinarith
  · rw [abs_of_neg hu0, abs_of_nonneg hv0] at h2; nlinarith
  · rw [abs_of_neg hu0, abs_of_neg hv0] at h2; nlinarith

theorem squash_abs_lt {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |(ε / 2) * (u / (1 + |u|))| < ε := by
  have hu : 0 < 1 + |u| := by linarith [abs_nonneg u]
  rw [abs_mul, abs_of_pos (by linarith : 0 < ε / 2), abs_div, abs_of_pos hu]
  have hfrac : |u| / (1 + |u|) < 1 := (div_lt_one hu).mpr (by linarith)
  nlinarith

theorem quasiAffine_imp_comm {n : ℕ} (ev y₀ : Fin n → ℂ)
    (hq : IsQuasiAffine (Set.range (pt ev y₀))) : ActiveCommensurable ev y₀ := by
  by_contra hnc
  obtain ⟨F, G, hFG⟩ := hq
  have hy₀_mem : y₀ ∈ Set.range (pt ev y₀) := ⟨0, by funext i; simp [pt]⟩
  have hy₀_notG : y₀ ∉ {x | ∀ q ∈ G, MvPolynomial.eval x q = 0} := by
    rw [hFG] at hy₀_mem
    exact hy₀_mem.2
  simp only [Set.mem_ofPred_eq, not_forall] at hy₀_notG
  obtain ⟨g, hgG, hg0⟩ := hy₀_notG
  have hAPY_sub_F : APY ev y₀ ⊆ {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} := by
    rw [← zariskiClosure_pt_eq_APY ev y₀]
    intro y hy p hpF
    apply hy p
    intro z hz
    rw [hFG] at hz
    exact hz.1 p hpF
  obtain ⟨i₀, i₁, r, hy₀i₀, hy₀i₁, hevi₀, hri₀, hri₁, hrrel⟩ := not_comm_exists_dir ev y₀ hnc
  let γ : ℝ → Fin n → ℂ := fun σ i => Complex.exp ((σ * r i : ℝ) : ℂ) * y₀ i
  have hγ_ATY : ∀ σ : ℝ, γ σ ∈ ATY ev y₀ := by
    intro σ
    refine ⟨fun i => by simp [γ, Complex.exp_ne_zero], fun a ha hrel => ?_⟩
    rw [prod_exp_mul]
    have hsum : ∑ i, (a i : ℂ) * ((σ * r i : ℝ) : ℂ) = 0 := by
      have : ∑ i, (a i : ℂ) * ((σ * r i : ℝ) : ℂ) =
          ((σ * ∑ i, (a i : ℝ) * r i : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hrrel a ha hrel, mul_zero, Complex.ofReal_zero]
    rw [hsum, Complex.exp_zero, one_mul]
  have hγ_F : ∀ σ : ℝ, γ σ ∈ {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} := by
    intro σ
    have hsub : ATY ev y₀ ⊆ APY ev y₀ := by
      rw [ATY_eq_APY_diff ev y₀]
      exact Set.sdiff_subset
    exact hAPY_sub_F (hsub (hγ_ATY σ))
  have hγ0 : γ 0 = y₀ := by
    funext i
    simp [γ]
  have hcont : Continuous (fun σ : ℝ => MvPolynomial.eval (γ σ) g) := by
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun i => ?_
      have h1 : Continuous (fun σ : ℝ => ((σ * r i : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
      exact (Complex.continuous_exp.comp h1).mul continuous_const
    exact (MvPolynomial.continuous_eval (p := g)).comp hγ_cont
  have hev_ne : ∀ᶠ σ in nhds (0 : ℝ), MvPolynomial.eval (γ σ) g ≠ 0 :=
    hcont.continuousAt.eventually_ne (by rw [hγ0]; exact hg0)
  rw [Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨ε, hε, hball⟩ := hev_ne
  let ψ : ℝ → ℝ := fun u => (ε / 2) * (u / (1 + |u|))
  let h : ℝ → Fin n → ℂ := fun u => γ (ψ u)
  have hh_mem : ∀ u : ℝ, h u ∈ {y | y ∈ Set.range (pt ev y₀) ∧ y i₀ = y₀ i₀} := by
    intro u
    refine ⟨?_, ?_⟩
    · rw [hFG]
      refine ⟨hγ_F (ψ u), ?_⟩
      intro hmemG
      have hdist : dist (ψ u) 0 < ε := by
        rw [Real.dist_eq, sub_zero]
        exact squash_abs_lt hε u
      exact hball hdist (hmemG g hgG)
    · simp [h, γ, hri₀]
  have hγ_inj : Function.Injective γ := by
    intro σ₁ σ₂ heq
    have h1 := congrFun heq i₁
    simp only [γ, hri₁, mul_one] at h1
    have h2 := mul_right_cancel₀ hy₀i₁ h1
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at h2
    exact Real.exp_injective h2
  have hh_inj : Function.Injective h := hγ_inj.comp (squash_inj hε)
  have hcount : (Set.range h).Countable :=
    (countable_slice ev y₀ i₀ hevi₀ hy₀i₀).mono (by rintro _ ⟨u, rfl⟩; exact hh_mem u)
  have hu : (Set.univ : Set ℝ).Countable := by
    refine (hcount.image (Function.invFun h)).mono ?_
    intro u _
    exact ⟨h u, ⟨u, rfl⟩, Function.leftInverse_invFun hh_inj u⟩
  exact Cardinal.not_countable_real hu

-- Part E: Zariski-closed and APY characterization

theorem closed_imp_eq_APY {n : ℕ} (ev y₀ : Fin n → ℂ) (hcl : ActiveClosedSpec ev y₀) :
    Set.range (pt ev y₀) = APY ev y₀ := by
  rcases hcl with hall0 | ⟨ω, k, hω0, hk, ⟨ipos, hypos, hkpos⟩, ⟨ineg, hyneg, hkneg⟩⟩
  · have hcomm : ActiveCommensurable ev y₀ := ⟨0, 0, fun i hi => by simp [hall0 i hi]⟩
    rw [comm_imp_eq_ATY ev y₀ hcomm]
    rw [ATY_eq_APY_diff ev y₀]
    ext y
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, map_prod, MvPolynomial.eval_X,
      Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    refine ⟨fun h => h.1, fun hy => ⟨hy, fun j hj => ?_⟩⟩
    let e : Fin n → ℤ := Pi.single j 1
    have hsingle := hy.2 e (fun i hi => by
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [e, hij]) (by
      rw [Finset.sum_eq_single j]
      · simp [e, hall0 j hj]
      · intro i _ hij; simp [e, hij]
      · intro h; exact absurd (Finset.mem_univ j) h)
    have hpos : ∀ z : Fin n → ℂ, ∏ i, z i ^ (e i).toNat = z j := fun z => by
      rw [Finset.prod_eq_single j]
      · simp [e]
      · intro i _ hij; simp [e, hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hneg : ∀ z : Fin n → ℂ, ∏ i, z i ^ (-e i).toNat = 1 := fun z =>
      Finset.prod_eq_one fun i _ => by
        by_cases hij : i = j
        · subst hij; simp [e]
        · simp [e, hij]
    rw [hpos y, hpos y₀, hneg y, hneg y₀, mul_one, mul_one] at hsingle
    rw [hsingle]
    exact hj
  · have hcomm : ActiveCommensurable ev y₀ := ⟨ω, k, hk⟩
    rw [comm_imp_eq_ATY ev y₀ hcomm]
    rw [ATY_eq_APY_diff ev y₀]
    ext y
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, map_prod, MvPolynomial.eval_X,
      Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    refine ⟨fun h => h.1, fun hy => ⟨hy, fun j hj => ?_⟩⟩
    rcases lt_trichotomy (k j) 0 with hkj_neg | hkj_zero | hkj_pos
    · have hne : j ≠ ipos := fun h => by rw [h] at hkj_neg; omega
      let a : Fin n → ℤ := Pi.single j (k ipos) + Pi.single ipos (-k j)
      have ha_supp : ∀ i, y₀ i = 0 → a i = 0 := by
        intro i hi
        have h1 : i ≠ j := fun h => hj (h ▸ hi)
        have h2 : i ≠ ipos := fun h => hypos (h ▸ hi)
        simp [a, h1, h2]
      have ha_rel : ∑ i, (a i : ℂ) * ev i = 0 := by
        simp only [a, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
          Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hk j hj, hk ipos hypos]
        push_cast
        ring
      have hapy := hy.2 a ha_supp ha_rel
      have hanonneg : ∀ i, 0 ≤ a i := fun i => by
        simp only [a, Pi.add_apply, Pi.single_apply]
        split_ifs <;> omega
      have hneg1 : ∀ z : Fin n → ℂ, ∏ i, z i ^ (-a i).toNat = 1 := fun z =>
        Finset.prod_eq_one fun i _ => by
          have := hanonneg i
          rw [show (-a i).toNat = 0 by omega, pow_zero]
      rw [hneg1 y, hneg1 y₀, mul_one, mul_one] at hapy
      intro hyj0
      have haj_pos : 0 < a j := by
        simp [a, hne, hkpos]
      have hlhs : ∏ i, y i ^ (a i).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hyj0]; exact zero_pow (by omega))
      have hrhs : ∏ i, y₀ i ^ (a i).toNat ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        by_cases hi : y₀ i = 0
        · rw [ha_supp i hi]; simp
        · exact pow_ne_zero _ hi
      rw [hlhs] at hapy
      exact hrhs hapy.symm
    · have hevj0 : ev j = 0 := by rw [hk j hj, hkj_zero]; simp
      let e : Fin n → ℤ := Pi.single j 1
      have hsingle := hy.2 e (fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [e, hij]) (by
        rw [Finset.sum_eq_single j]
        · simp [e, hevj0]
        · intro i _ hij; simp [e, hij]
        · intro h; exact absurd (Finset.mem_univ j) h)
      have hpos : ∀ z : Fin n → ℂ, ∏ i, z i ^ (e i).toNat = z j := fun z => by
        rw [Finset.prod_eq_single j]
        · simp [e]
        · intro i _ hij; simp [e, hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hneg : ∀ z : Fin n → ℂ, ∏ i, z i ^ (-e i).toNat = 1 := fun z =>
        Finset.prod_eq_one fun i _ => by
          by_cases hij : i = j
          · subst hij; simp [e]
          · simp [e, hij]
      rw [hpos y, hpos y₀, hneg y, hneg y₀, mul_one, mul_one] at hsingle
      rw [hsingle]
      exact hj
    · have hne : j ≠ ineg := fun h => by rw [h] at hkj_pos; omega
      let a : Fin n → ℤ := Pi.single j (-k ineg) + Pi.single ineg (k j)
      have ha_supp : ∀ i, y₀ i = 0 → a i = 0 := by
        intro i hi
        have h1 : i ≠ j := fun h => hj (h ▸ hi)
        have h2 : i ≠ ineg := fun h => hyneg (h ▸ hi)
        simp [a, h1, h2]
      have ha_rel : ∑ i, (a i : ℂ) * ev i = 0 := by
        simp only [a, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
          Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hk j hj, hk ineg hyneg]
        push_cast
        ring
      have hapy := hy.2 a ha_supp ha_rel
      have hanonneg : ∀ i, 0 ≤ a i := fun i => by
        simp only [a, Pi.add_apply, Pi.single_apply]
        split_ifs <;> omega
      have hneg1 : ∀ z : Fin n → ℂ, ∏ i, z i ^ (-a i).toNat = 1 := fun z =>
        Finset.prod_eq_one fun i _ => by
          have := hanonneg i
          rw [show (-a i).toNat = 0 by omega, pow_zero]
      rw [hneg1 y, hneg1 y₀, mul_one, mul_one] at hapy
      intro hyj0
      have haj_pos : 0 < a j := by
        simp [a, hne]
        omega
      have hlhs : ∏ i, y i ^ (a i).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hyj0]; exact zero_pow (by omega))
      have hrhs : ∏ i, y₀ i ^ (a i).toNat ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        by_cases hi : y₀ i = 0
        · rw [ha_supp i hi]; simp
        · exact pow_ne_zero _ hi
      rw [hlhs] at hapy
      exact hrhs hapy.symm

theorem nonneg_limit_mem_APY {n : ℕ} (ev y₀ : Fin n → ℂ) (ω : ℂ) (k : Fin n → ℤ)
    (hω0 : ω ≠ 0) (hk : ∀ i, y₀ i ≠ 0 → ev i = (k i : ℂ) * ω)
    (hknonneg : ∀ i, y₀ i ≠ 0 → 0 ≤ k i)
    (i₀ : Fin n) (hy₀i₀ : y₀ i₀ ≠ 0) (hki₀ : 0 < k i₀) :
    Set.range (pt ev y₀) ≠ APY ev y₀ := by
  classical
  intro hEq
  let ystar : Fin n → ℂ := fun i => if y₀ i ≠ 0 ∧ k i = 0 then y₀ i else 0
  have hystar_mem : ystar ∈ APY ev y₀ := by
    refine ⟨fun i hi => by simp [ystar, hi], fun a ha hrel => ?_⟩
    have hsumZ : ∑ i ∈ Finset.univ.filter (fun i => y₀ i ≠ 0), a i * k i = 0 := by
      set I : Finset (Fin n) := Finset.univ.filter (fun i => y₀ i ≠ 0)
      have hsumC : ((∑ i ∈ I, a i * k i : ℤ) : ℂ) * ω = 0 := by
        calc
          ((∑ i ∈ I, a i * k i : ℤ) : ℂ) * ω
            = ∑ i ∈ I, (a i : ℂ) * ((k i : ℂ) * ω) := by
              rw [Int.cast_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              push_cast; ring
          _ = ∑ i ∈ I, (a i : ℂ) * ev i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hk i (Finset.mem_filter.mp hi).2]
          _ = ∑ i, (a i : ℂ) * ev i := by
              refine Finset.sum_subset (Finset.subset_univ I) fun i _ hni => ?_
              have hi0 : y₀ i = 0 := by
                by_contra h
                exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rw [ha i hi0, Int.cast_zero, zero_mul]
          _ = 0 := hrel
      have hC0 := (mul_eq_zero.mp hsumC).resolve_right hω0
      exact Int.cast_eq_zero.mp hC0
    by_cases hpos : ∃ j, y₀ j ≠ 0 ∧ 0 < k j ∧ 0 < a j
    · obtain ⟨j, hyj, hkj, haj⟩ := hpos
      have hneg_ex : ∃ j', y₀ j' ≠ 0 ∧ 0 < k j' ∧ a j' < 0 := by
        by_contra hall
        push Not at hall
        have hnonneg : ∀ i ∈ Finset.univ.filter (fun i => y₀ i ≠ 0), 0 ≤ a i * k i := by
          intro i hi
          have hyi : y₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hki := hknonneg i hyi
          rcases eq_or_lt_of_le hki with h0 | hgt
          · rw [← h0, mul_zero]
          · exact mul_nonneg (hall i hyi hgt) hki
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumZ j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩)
        have hgt0 : 0 < a j * k j := mul_pos haj hkj
        linarith
      obtain ⟨j', hyj', hkj', haj'⟩ := hneg_ex
      have hp0 : ∏ i, ystar i ^ (a i).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by
          have hkj0 : k j ≠ 0 := by omega
          simp [ystar, hkj0, zero_pow (show (a j).toNat ≠ 0 by omega)])
      have hn0 : ∏ i, ystar i ^ (-a i).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j') (by
          have hkj'0 : k j' ≠ 0 := by omega
          simp [ystar, hkj'0, zero_pow (show (-a j').toNat ≠ 0 by omega)])
      rw [hp0, hn0, zero_mul, mul_zero]
    · push Not at hpos
      have hnonpos : ∀ i ∈ Finset.univ.filter (fun i => y₀ i ≠ 0), a i * k i ≤ 0 := by
        intro i hi
        have hyi : y₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hki := hknonneg i hyi
        rcases eq_or_lt_of_le hki with h0 | hgt
        · rw [← h0, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hpos i hyi hgt) hki
      have hall_zero : ∀ i ∈ Finset.univ.filter (fun i => y₀ i ≠ 0), a i * k i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsumZ
      have heq_pow : ∀ e : Fin n → ℕ, (∀ i, a i = 0 → e i = 0) →
          ∏ i, ystar i ^ e i = ∏ i, y₀ i ^ e i := by
        intro e he
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hyi : y₀ i = 0
        · rw [he i (ha i hyi), pow_zero, pow_zero]
        · by_cases hki : k i = 0
          · simp [ystar, hyi, hki]
          · have hmul0 := hall_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
            have hai0 : a i = 0 := (mul_eq_zero.mp hmul0).resolve_right hki
            rw [he i hai0, pow_zero, pow_zero]
      rw [heq_pow (fun i => (a i).toNat) (fun i h => by simp [h]),
        heq_pow (fun i => (-a i).toNat) (fun i h => by simp [h])]
  rw [← hEq] at hystar_mem
  obtain ⟨t, ht⟩ := hystar_mem
  have hi₀ := congrFun ht i₀
  have hki₀_ne : k i₀ ≠ 0 := by omega
  simp only [pt, ystar, hki₀_ne, and_false, ite_false] at hi₀
  exact mul_ne_zero (Complex.exp_ne_zero _) hy₀i₀ hi₀

theorem eq_APY_imp_closed {n : ℕ} (ev y₀ : Fin n → ℂ)
    (hEq : Set.range (pt ev y₀) = APY ev y₀) : ActiveClosedSpec ev y₀ := by
  have halg : IsAlgebraicSet (Set.range (pt ev y₀)) := by
    rw [isAlgebraicSet_iff_eq_zariskiClosure, zariskiClosure_pt_eq_APY ev y₀]
    exact hEq
  have hqa : IsQuasiAffine (Set.range (pt ev y₀)) := by
    obtain ⟨F, hF⟩ := halg
    refine ⟨F, {1}, ?_⟩
    rw [hF]
    ext y
    simp
  obtain ⟨ω, k, hk⟩ := quasiAffine_imp_comm ev y₀ hqa
  by_cases hall0 : ∀ i, y₀ i ≠ 0 → ev i = 0
  · exact Or.inl hall0
  · push Not at hall0
    obtain ⟨i₀, hy₀i₀, hevi₀⟩ := hall0
    have hω0 : ω ≠ 0 := by
      intro h0
      have := hk i₀ hy₀i₀
      rw [h0, mul_zero] at this
      exact hevi₀ this
    have hki₀ : k i₀ ≠ 0 := by
      intro h0
      have := hk i₀ hy₀i₀
      rw [h0, Int.cast_zero, zero_mul] at this
      exact hevi₀ this
    right
    refine ⟨ω, k, hω0, hk, ?_, ?_⟩
    · by_contra hnopos
      push Not at hnopos
      have hk' : ∀ i, y₀ i ≠ 0 → ev i = ((-k i : ℤ) : ℂ) * (-ω) := fun i hi => by
        rw [hk i hi]; push_cast; ring
      have hknonneg : ∀ i, y₀ i ≠ 0 → 0 ≤ -k i := fun i hi => by have := hnopos i hi; omega
      have hki₀_neg : k i₀ < 0 := lt_of_le_of_ne (hnopos i₀ hy₀i₀) hki₀
      exact nonneg_limit_mem_APY ev y₀ (-ω) (fun i => -k i) (neg_ne_zero.mpr hω0) hk'
        hknonneg i₀ hy₀i₀ (by omega) hEq
    · by_contra hnoneg
      push Not at hnoneg
      have hki₀_pos : 0 < k i₀ := lt_of_le_of_ne (hnoneg i₀ hy₀i₀) hki₀.symm
      exact nonneg_limit_mem_APY ev y₀ ω k hω0 hk hnoneg i₀ hy₀i₀ hki₀_pos hEq

-- Part F: Combined diagonal theorem

theorem diag_part1 {n : ℕ} (ev y₀ : Fin n → ℂ) :
    zariskiClosure (Set.range (pt ev y₀)) = APY ev y₀ ∧
    (IsQuasiAffine (Set.range (pt ev y₀)) ↔ ActiveCommensurable ev y₀) ∧
    (Set.range (pt ev y₀) = ATY ev y₀ ↔ ActiveCommensurable ev y₀) ∧
    (IsAlgebraicSet (Set.range (pt ev y₀)) ↔ ActiveClosedSpec ev y₀) ∧
    (Set.range (pt ev y₀) = APY ev y₀ ↔ ActiveClosedSpec ev y₀) := by
  have hzc := zariskiClosure_pt_eq_APY ev y₀
  have hqa : IsQuasiAffine (Set.range (pt ev y₀)) ↔ ActiveCommensurable ev y₀ :=
    ⟨quasiAffine_imp_comm ev y₀, fun h => eq_ATY_imp_quasiAffine ev y₀ (comm_imp_eq_ATY ev y₀ h)⟩
  have haty : Set.range (pt ev y₀) = ATY ev y₀ ↔ ActiveCommensurable ev y₀ :=
    ⟨fun h => quasiAffine_imp_comm ev y₀ (eq_ATY_imp_quasiAffine ev y₀ h), comm_imp_eq_ATY ev y₀⟩
  have hapy : Set.range (pt ev y₀) = APY ev y₀ ↔ ActiveClosedSpec ev y₀ :=
    ⟨eq_APY_imp_closed ev y₀, closed_imp_eq_APY ev y₀⟩
  have halg : IsAlgebraicSet (Set.range (pt ev y₀)) ↔ ActiveClosedSpec ev y₀ := by
    rw [isAlgebraicSet_iff_eq_zariskiClosure, hzc]
    exact hapy
  exact ⟨hzc, hqa, haty, halg, hapy⟩

end OMA.P_mo_444674_c3

open OMA.P_mo_444674_c3 OMA.S_mo_444674_c3 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_444674_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n V ev x₀ hV
    dsimp only
    have hinj := Set.preimage_injective.mpr (f_surj V hV)
    rw [transfer V hV ev x₀, allTorus_eq, allPoly_eq,
      zariskiClosure_preimage V hV, isQuasiAffine_preimage V hV,
      isAlgebraicSet_preimage V hV, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
    exact diag_part1 ev (V⁻¹ *ᵥ x₀)
  · intro n V ev hV
    dsimp only
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    constructor
    · constructor
      · intro hall
        have h1 := hall (V *ᵥ fun _ => 1)
        rw [transfer V hV ev, isQuasiAffine_preimage V hV] at h1
        have hcomm := (diag_part1 ev (V⁻¹ *ᵥ (V *ᵥ fun _ => 1))).2.1.mp h1
        obtain ⟨ω, k, hk⟩ := hcomm
        refine ⟨ω, k, fun i => hk i ?_⟩
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        exact one_ne_zero
      · rintro ⟨ω, k, hk⟩ x₀
        rw [transfer V hV ev, isQuasiAffine_preimage V hV]
        exact (diag_part1 ev (V⁻¹ *ᵥ x₀)).2.1.mpr ⟨ω, k, fun i _ => hk i⟩
    · constructor
      · intro hall
        funext j
        have hj := hall (V *ᵥ Pi.single j 1)
        rw [transfer V hV ev, isAlgebraicSet_preimage V hV] at hj
        have hcl := (diag_part1 ev (V⁻¹ *ᵥ (V *ᵥ Pi.single j 1))).2.2.2.1.mp hj
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hcl
        rcases hcl with hall0 | ⟨ω, k, hω0, hk, ⟨i1, hi1, hk1⟩, ⟨i2, hi2, hk2⟩⟩
        · exact hall0 j (by simp)
        · have heq1 : i1 = j := by
            by_contra h
            exact hi1 (by simp [h])
          have heq2 : i2 = j := by
            by_contra h
            exact hi2 (by simp [h])
          subst heq1
          subst heq2
          omega
      · rintro rfl x₀
        rw [transfer V hV 0, isAlgebraicSet_preimage V hV]
        exact (diag_part1 0 (V⁻¹ *ᵥ x₀)).2.2.2.1.mpr (Or.inl fun _ _ => rfl)
  · intro V ev a x₀ hV h₀ ha hrel
    have hinj := Set.preimage_injective.mpr (f_surj V hV)
    rw [transfer V hV ev x₀, torus_eq, poly_eq, hinj.eq_iff, hinj.eq_iff]
    exact ⟨one_T_iff ev _ a h₀ ha hrel, one_P_iff ev _ a h₀ ha hrel⟩
  · intro V ev a x₀ hV h₀ ha hrel
    have hinj := Set.preimage_injective.mpr (f_surj V hV)
    rw [transfer V hV ev x₀, torus_eq, poly_eq, hinj.eq_iff, hinj.eq_iff]
    exact ⟨two_T_iff ev _ a h₀ ha hrel, two_P_iff ev _ a h₀ ha hrel⟩
  · intro n hn V ev a x₀ hV h₀ _ hrel
    have hinj := Set.preimage_injective.mpr (f_surj V hV)
    rw [transfer V hV ev x₀, torus_eq, poly_eq]
    refine ⟨fun h => three_ne hn ev _ a h₀ (hinj h), fun h => ?_⟩
    apply three_ne hn ev _ a h₀
    have hP := hinj h
    exact le_antisymm (orb_sub ev _ a h₀ hrel) (hP ▸ T_sub_P a _ h₀)
