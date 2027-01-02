import OMAStatements.S_mo_449226_c2

namespace OMA.P_mo_449226_c2

open OMA.S_mo_449226_c2

universe u

section PBasis

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]

abbrev PExp (p : ℕ) (B : Set k) := { e : B →₀ ℕ // ∀ b : B, e b < p }

abbrev PExpPow (p : ℕ) (B : Set k) (n : ℕ) := { e : B →₀ ℕ // ∀ b : B, e b < p ^ n }

def monVal {B : Set k} (e : B →₀ ℕ) : k :=
  e.prod fun b n => (b : k) ^ n

lemma monVal_zero {B : Set k} : monVal (0 : B →₀ ℕ) = 1 := by
  simp [monVal]

lemma monVal_single {B : Set k} (b : B) (n : ℕ) :
    monVal (Finsupp.single b n) = (b : k) ^ n := by
  simp [monVal, Finsupp.prod_single_index]

lemma monVal_add {B : Set k} (e₁ e₂ : B →₀ ℕ) :
    monVal (e₁ + e₂) = monVal e₁ * monVal e₂ := by
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

lemma monVal_smul {B : Set k} (m : ℕ) (e : B →₀ ℕ) :
    monVal (m • e) = (monVal e) ^ m := by
  induction e using Finsupp.induction with
  | zero => simp [monVal_zero]
  | single_add b r e hb hr ih =>
    rw [smul_add, monVal_add, monVal_add, mul_pow, ih, Finsupp.smul_single,
      monVal_single, monVal_single, smul_eq_mul, mul_comm m r, pow_mul]

def pEval (p : ℕ) (B : Set k) (c : PExp p B →₀ k) : k :=
  c.sum fun e a => a ^ p * monVal e.1

def pEvalPow (p : ℕ) (B : Set k) (n : ℕ) (c : PExpPow p B n →₀ k) : k :=
  c.sum fun e a => a ^ (p ^ n) * monVal e.1

lemma monVal_mapDomain {A C : Set k} (g : A → C) (hg : ∀ a : A, (g a : k) = (a : k))
    (e : A →₀ ℕ) : monVal (e.mapDomain g) = monVal e := by
  induction e using Finsupp.induction with
  | zero => simp [monVal_zero]
  | single_add a r e ha hr ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, monVal_add, monVal_add,
      monVal_single, monVal_single, hg a, ih]

lemma pEval_zero (B : Set k) : pEval p B 0 = 0 := by
  simp [pEval]

lemma pEval_single (B : Set k) (e : PExp p B) (a : k) :
    pEval p B (Finsupp.single e a) = a ^ p * monVal e.1 := by
  rw [pEval, Finsupp.sum_single_index]
  simp [zero_pow hp.out.ne_zero]

lemma pEval_add (B : Set k) (c₁ c₂ : PExp p B →₀ k) :
    pEval p B (c₁ + c₂) = pEval p B c₁ + pEval p B c₂ := by
  classical
  rw [pEval, pEval, pEval]
  exact Finsupp.sum_add_index'
    (fun _ => by simp [zero_pow hp.out.ne_zero])
    (fun _ a b => by rw [add_pow_char, add_mul])

lemma pEval_neg (B : Set k) (c : PExp p B →₀ k) :
    pEval p B (-c) = -pEval p B c := by
  have h := pEval_add (p := p) B c (-c)
  rw [add_neg_cancel, pEval_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma pEval_sub (B : Set k) (c₁ c₂ : PExp p B →₀ k) :
    pEval p B (c₁ - c₂) = pEval p B c₁ - pEval p B c₂ := by
  rw [sub_eq_add_neg, pEval_add, pEval_neg, ← sub_eq_add_neg]

lemma pEvalPow_zero (B : Set k) (n : ℕ) : pEvalPow p B n 0 = 0 := by
  simp [pEvalPow]

lemma pEvalPow_single (B : Set k) (n : ℕ) (e : PExpPow p B n) (a : k) :
    pEvalPow p B n (Finsupp.single e a) = a ^ (p ^ n) * monVal e.1 := by
  rw [pEvalPow, Finsupp.sum_single_index]
  simp [zero_pow (pow_ne_zero n hp.out.ne_zero)]

lemma pEvalPow_add (B : Set k) (n : ℕ) (c₁ c₂ : PExpPow p B n →₀ k) :
    pEvalPow p B n (c₁ + c₂) = pEvalPow p B n c₁ + pEvalPow p B n c₂ := by
  classical
  rw [pEvalPow, pEvalPow, pEvalPow]
  exact Finsupp.sum_add_index'
    (fun _ => by simp [zero_pow (pow_ne_zero n hp.out.ne_zero)])
    (fun _ a b => by rw [add_pow_char_pow, add_mul])

lemma pEvalPow_sub (B : Set k) (n : ℕ) (c₁ c₂ : PExpPow p B n →₀ k) :
    pEvalPow p B n (c₁ - c₂) = pEvalPow p B n c₁ - pEvalPow p B n c₂ := by
  have h : pEvalPow p B n (c₁ - c₂) + pEvalPow p B n c₂ = pEvalPow p B n c₁ := by
    rw [← pEvalPow_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

lemma pEval_injective_iff (B : Set k) :
    Function.Injective (pEval p B) ↔ ∀ c : PExp p B →₀ k, pEval p B c = 0 → c = 0 := by
  constructor
  · intro hinj c hc
    apply hinj
    rw [hc, pEval_zero]
  · intro h c₁ c₂ heq
    have hsub : pEval p B (c₁ - c₂) = 0 := by rw [pEval_sub, heq, sub_self]
    exact sub_eq_zero.mp (h _ hsub)

lemma pEvalPow_injective_iff (B : Set k) (n : ℕ) :
    Function.Injective (pEvalPow p B n) ↔
      ∀ c : PExpPow p B n →₀ k, pEvalPow p B n c = 0 → c = 0 := by
  constructor
  · intro hinj c hc
    apply hinj
    rw [hc, pEvalPow_zero]
  · intro h c₁ c₂ heq
    have hsub : pEvalPow p B n (c₁ - c₂) = 0 := by rw [pEvalPow_sub, heq, sub_self]
    exact sub_eq_zero.mp (h _ hsub)

def pSpanSubfield (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p] (B : Set k) :
    Subfield k where
  carrier := Set.range (pEval p B)
  zero_mem' := ⟨0, pEval_zero B⟩
  one_mem' := ⟨Finsupp.single ⟨0, fun _ => hp.out.pos⟩ 1, by
    rw [pEval_single, one_pow, monVal_zero, mul_one]⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, pEval_add B c₁ c₂⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, pEval_neg B c⟩
  mul_mem' := by
    classical
    have hsingle : ∀ (e₁ e₂ : PExp p B) (a₁ a₂ : k),
        (a₁ ^ p * monVal e₁.1) * (a₂ ^ p * monVal e₂.1) ∈ Set.range (pEval p B) := by
      intro e₁ e₂ a₁ a₂
      let q : B →₀ ℕ := (e₁.1 + e₂.1).mapRange (· / p) (Nat.zero_div p)
      let r : PExp p B := ⟨(e₁.1 + e₂.1).mapRange (· % p) (Nat.zero_mod p),
        fun b => by simp only [Finsupp.mapRange_apply, Finsupp.add_apply]; exact Nat.mod_lt _ hp.out.pos⟩
      have hdecomp : e₁.1 + e₂.1 = p • q + r.1 := by
        ext b
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
          smul_eq_mul, q, r]
        exact (Nat.div_add_mod _ p).symm
      refine ⟨Finsupp.single r (a₁ * a₂ * monVal q), ?_⟩
      rw [pEval_single, mul_pow, mul_pow, ← monVal_smul, mul_assoc, ← monVal_add, ← hdecomp,
        monVal_add]
      ring
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    rw [pEval, pEval, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    have hadd : ∀ {x y : k}, x ∈ Set.range (pEval p B) → y ∈ Set.range (pEval p B) →
        x + y ∈ Set.range (pEval p B) := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, pEval_add B u v⟩
    have hzero : (0 : k) ∈ Set.range (pEval p B) := ⟨0, pEval_zero B⟩
    refine Finset.sum_induction _ (· ∈ Set.range (pEval p B)) (fun _ _ => hadd) hzero ?_
    intro e₁ _
    rw [Finset.mul_sum]
    refine Finset.sum_induction _ (· ∈ Set.range (pEval p B)) (fun _ _ => hadd) hzero ?_
    intro e₂ _
    exact hsingle e₁ e₂ (c₁ e₁) (c₂ e₂)
  inv_mem' := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact ⟨0, pEval_zero B⟩
    · have hpow_mem : ∀ n : ℕ, x ^ n ∈ Set.range (pEval p B) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]
          exact ⟨Finsupp.single ⟨0, fun _ => hp.out.pos⟩ 1, by
            rw [pEval_single, one_pow, monVal_zero, mul_one]⟩
        | succ n ih =>
          rw [pow_succ]
          classical
          rcases ih with ⟨c₁, hc₁⟩
          rcases hx with ⟨c₂, hc₂⟩
          rw [← hc₁, ← hc₂]
          have hsingle : ∀ (e₁ e₂ : PExp p B) (a₁ a₂ : k),
              (a₁ ^ p * monVal e₁.1) * (a₂ ^ p * monVal e₂.1) ∈ Set.range (pEval p B) := by
            intro e₁ e₂ a₁ a₂
            let q : B →₀ ℕ := (e₁.1 + e₂.1).mapRange (· / p) (Nat.zero_div p)
            let r : PExp p B := ⟨(e₁.1 + e₂.1).mapRange (· % p) (Nat.zero_mod p),
              fun b => by simp only [Finsupp.mapRange_apply, Finsupp.add_apply]; exact Nat.mod_lt _ hp.out.pos⟩
            have hdecomp : e₁.1 + e₂.1 = p • q + r.1 := by
              ext b
              simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
                smul_eq_mul, q, r]
              exact (Nat.div_add_mod _ p).symm
            refine ⟨Finsupp.single r (a₁ * a₂ * monVal q), ?_⟩
            rw [pEval_single, mul_pow, mul_pow, ← monVal_smul, mul_assoc, ← monVal_add, ← hdecomp,
              monVal_add]
            ring
          have hadd : ∀ {u v : k}, u ∈ Set.range (pEval p B) → v ∈ Set.range (pEval p B) →
              u + v ∈ Set.range (pEval p B) := by
            rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, pEval_add B u v⟩
          have hzero : (0 : k) ∈ Set.range (pEval p B) := ⟨0, pEval_zero B⟩
          rw [pEval, pEval, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
          refine Finset.sum_induction _ (· ∈ Set.range (pEval p B)) (fun _ _ => hadd) hzero ?_
          intro e₁ _
          rw [Finset.mul_sum]
          refine Finset.sum_induction _ (· ∈ Set.range (pEval p B)) (fun _ _ => hadd) hzero ?_
          intro e₂ _
          exact hsingle e₁ e₂ (c₁ e₁) (c₂ e₂)
      have hinv_eq : x⁻¹ = (x⁻¹) ^ p * x ^ (p - 1) := by
        have hmul : x ^ p = x ^ (p - 1) * x := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
        rw [inv_pow, hmul, mul_inv, mul_right_comm,
          inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
      rw [hinv_eq]
      rcases hpow_mem (p - 1) with ⟨c, hc⟩
      rw [← hc]
      refine ⟨c.mapRange (fun a => x⁻¹ * a) (mul_zero _), ?_⟩
      classical
      rw [pEval, pEval, Finsupp.sum_mapRange_index (fun _ => by simp [hp.out.ne_zero]),
        Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_pow, mul_assoc]

lemma pow_p_mem_pSpanSubfield (B : Set k) (a : k) : a ^ p ∈ pSpanSubfield p k B := by
  exact ⟨Finsupp.single ⟨0, fun _ => hp.out.pos⟩ a, by
    rw [pEval_single, monVal_zero, mul_one]⟩

lemma subset_pSpanSubfield (B : Set k) : B ⊆ (pSpanSubfield p k B : Set k) := by
  intro b hb
  refine ⟨Finsupp.single ⟨Finsupp.single ⟨b, hb⟩ 1, fun b' => ?_⟩ 1, ?_⟩
  · classical
    by_cases h : b' = ⟨b, hb⟩
    · subst h; simpa using hp.out.one_lt
    · simp [Finsupp.single_eq_of_ne h, hp.out.pos]
  · rw [pEval_single, one_pow, one_mul, monVal_single, pow_one]

lemma coeff_X_sub_C_pow_pred (y : k) :
    ∀ d : ℕ, 1 ≤ d → ((Polynomial.X - Polynomial.C y) ^ d).coeff (d - 1) = -(d : k) * y := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp [Polynomial.coeff_X, Polynomial.coeff_C]
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C]
      have hdeg : ((Polynomial.X - Polynomial.C y) ^ (d' + 1)).coeff (d' + 1) = 1 := by
        have hm : ((Polynomial.X - Polynomial.C y) ^ (d' + 1)).Monic :=
          (Polynomial.monic_X_sub_C y).pow (d' + 1)
        have hnd : ((Polynomial.X - Polynomial.C y) ^ (d' + 1)).natDegree = d' + 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simpa [Polynomial.leadingCoeff, hnd] using hm.leadingCoeff
      have hih := ih (Nat.succ_pos d')
      simp only [Nat.add_sub_cancel] at hih
      rw [hih, hdeg]
      push_cast
      ring

lemma monic_dvd_X_sub_C_pow {y : k} :
    ∀ {n : ℕ} {g : Polynomial k}, g.Monic → g ∣ (Polynomial.X - Polynomial.C y) ^ n →
      ∃ d ≤ n, g = (Polynomial.X - Polynomial.C y) ^ d := by
  intro n
  induction n with
  | zero =>
    intro g hg hdvd
    rw [pow_zero] at hdvd
    refine ⟨0, le_rfl, ?_⟩
    rw [pow_zero]
    exact Polynomial.eq_one_of_monic_natDegree_zero hg
      (Nat.eq_zero_of_le_zero (by
        have h := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
        simpa using h))
  | succ n ih =>
    intro g hg hdvd
    by_cases hr : g.IsRoot y
    · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq_monic : q.Monic := by
        have h1 := hg.leadingCoeff
        rw [hq, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C y).leadingCoeff, one_mul] at h1
        exact h1
      have hq_dvd : q ∣ (Polynomial.X - Polynomial.C y) ^ n := by
        rcases hdvd with ⟨r, hr'⟩
        rw [hq, pow_succ', mul_assoc] at hr'
        have hcancel := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero y) hr'
        exact ⟨r, hcancel⟩
      obtain ⟨d, hd, rfl⟩ := ih hq_monic hq_dvd
      exact ⟨d + 1, Nat.succ_le_succ hd, by rw [hq, pow_succ']⟩
    · have hcop : IsCoprime g (Polynomial.X - Polynomial.C y) := by
        have hirr : Irreducible (Polynomial.X - Polynomial.C y) :=
          Polynomial.irreducible_X_sub_C y
        rw [isCoprime_comm]
        exact hirr.coprime_iff_not_dvd.mpr fun h => hr (Polynomial.dvd_iff_isRoot.mp h)
      have hdvd1 : g ∣ 1 := by
        have hcop_pow : IsCoprime g ((Polynomial.X - Polynomial.C y) ^ (n + 1)) :=
          hcop.pow_right
        have h := hcop_pow.dvd_of_dvd_mul_left (by rw [mul_one]; exact hdvd)
        exact h
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero hg
        (Nat.eq_zero_of_le_zero (by
          have h := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
          simpa using h))

lemma no_nonzero_poly_lt_p (F : Subfield k) (hkp : ∀ a : k, a ^ p ∈ F) {y : k} (hy : y ∉ F)
    (P : Polynomial F) (hP0 : P ≠ 0) (hPdeg : P.natDegree < p)
    (hProot : (P.map F.subtype).eval y = 0) : False := by
  classical
  let Q : Polynomial F := Polynomial.X ^ p - Polynomial.C ⟨y ^ p, hkp y⟩
  have hQroot : (Q.map F.subtype).eval y = 0 := by
    simp [Q]
  let g₀ : Polynomial F := EuclideanDomain.gcd P Q
  have hg₀_dvd_P : g₀ ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hg₀_dvd_Q : g₀ ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hg₀_dvd_P
    exact hP0 hg₀_dvd_P
  let g : Polynomial F := Polynomial.C (g₀.leadingCoeff)⁻¹ * g₀
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)]
  have hc_inv : Polynomial.C g₀.leadingCoeff⁻¹ * Polynomial.C g₀.leadingCoeff = (1 : Polynomial F) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne), map_one]
  have hg_dvd_P : g ∣ P := by
    rcases hg₀_dvd_P with ⟨r, hr⟩
    refine ⟨Polynomial.C g₀.leadingCoeff * r, ?_⟩
    calc
      P = 1 * (g₀ * r) := by rw [one_mul, hr]
      _ = (Polynomial.C g₀.leadingCoeff⁻¹ * Polynomial.C g₀.leadingCoeff) * (g₀ * r) := by
          rw [hc_inv]
      _ = g * (Polynomial.C g₀.leadingCoeff * r) := by dsimp only [g]; ring
  have hg_dvd_Q : g ∣ Q := by
    rcases hg₀_dvd_Q with ⟨r, hr⟩
    refine ⟨Polynomial.C g₀.leadingCoeff * r, ?_⟩
    calc
      Q = 1 * (g₀ * r) := by rw [one_mul, hr]
      _ = (Polynomial.C g₀.leadingCoeff⁻¹ * Polynomial.C g₀.leadingCoeff) * (g₀ * r) := by
          rw [hc_inv]
      _ = g * (Polynomial.C g₀.leadingCoeff * r) := by dsimp only [g]; ring
  have hg_root : (g.map F.subtype).eval y = 0 := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P Q
    have h1 : Polynomial.eval y ((EuclideanDomain.gcd P Q).map F.subtype) = 0 := by
      rw [hbez, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hProot, hQroot]
      simp
    simp [g, g₀, h1]
  have hQ_map : Q.map F.subtype = (Polynomial.X - Polynomial.C y) ^ p := by
    have hsub : (Polynomial.X - Polynomial.C y : Polynomial k) ^ p =
        Polynomial.X ^ p - (Polynomial.C y) ^ p := by
      have : CharP (Polynomial k) p := Polynomial.charP
      exact sub_pow_char Polynomial.X (Polynomial.C y)
    rw [hsub, ← map_pow]
    simp [Q]
  have hg_map_monic : (g.map F.subtype).Monic := hg_monic.map F.subtype
  have hg_map_dvd : g.map F.subtype ∣ (Polynomial.X - Polynomial.C y) ^ p := by
    rw [← hQ_map]
    exact Polynomial.map_dvd F.subtype hg_dvd_Q
  obtain ⟨d, _, hgd⟩ := monic_dvd_X_sub_C_pow hg_map_monic hg_map_dvd
  have hd_lt : d < p := by
    have h1 : (g.map F.subtype).natDegree = d := by
      rw [hgd, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have h2 : (g.map F.subtype).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective F.subtype_injective _
    have h3 : g.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_P hP0
    omega
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at hgd
    rw [hgd, Polynomial.eval_one] at hg_root
    exact one_ne_zero hg_root
  have hcoeff_mem : ((g.map F.subtype).coeff (d - 1)) ∈ F := by
    rw [Polynomial.coeff_map]
    exact (g.coeff (d - 1)).2
  rw [hgd, coeff_X_sub_C_pow_pred y d hd_pos] at hcoeff_mem
  have hd_ne : (d : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d := (CharP.cast_eq_zero_iff k p d).mp h0
    have hle : p ≤ d := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg_d_mem : (-(d : k)) ∈ F := F.neg_mem (natCast_mem F d)
  have hinv_mem : (-(d : k))⁻¹ ∈ F := F.inv_mem hneg_d_mem
  have hy_mem : y ∈ F := by
    have hmul := F.mul_mem hinv_mem hcoeff_mem
    rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hd_ne), one_mul] at hmul
    exact hmul
  exact hy hy_mem

lemma isPIndep_insert {B : Set k} (hB : Function.Injective (pEval p B))
    {y : k} (hy : y ∉ pSpanSubfield p k B) :
    Function.Injective (pEval p (insert y B)) := by
  classical
  have hyB : y ∉ B := fun h => hy (subset_pSpanSubfield B h)
  rw [pEval_injective_iff]
  intro c hc
  let F := pSpanSubfield p k B
  let yElem : (insert y B : Set k) := ⟨y, Set.mem_insert y B⟩
  let embIns : B → (insert y B : Set k) := fun b => ⟨b.1, Set.mem_insert_of_mem y b.2⟩
  have hembIns_inj : Function.Injective embIns :=
    fun _ _ h => Subtype.ext (congrArg (fun z : (insert y B : Set k) => z.1) h)
  have hne_emb : ∀ b : B, embIns b ≠ yElem := by
    intro b h
    have hby : (b : k) = y := congrArg (fun z : (insert y B : Set k) => z.1) h
    exact hyB (hby ▸ b.2)
  have hmap_yElem : ∀ e : PExp p B, (e.1.mapDomain embIns) yElem = 0 := by
    intro e
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨b, hb⟩
    exact hne_emb b hb
  let restExp : PExp p (insert y B) → PExp p B := fun e =>
    ⟨e.1.comapDomain embIns (Set.injOn_of_injective hembIns_inj),
      fun b => by
        simpa [Finsupp.comapDomain_apply] using e.2 (embIns b)⟩
  let liftExp : Fin p → PExp p B → PExp p (insert y B) := fun j e =>
    ⟨Finsupp.single yElem j.1 + e.1.mapDomain embIns,
      fun x => by
        by_cases hx : x = yElem
        · subst hx
          simp [hmap_yElem e, j.2]
        · have hxB : x.1 ∈ B := by
            rcases x.2 with hxy | hxB
            · exact absurd (Subtype.ext hxy) hx
            · exact hxB
          have h1 : Finsupp.single yElem j.1 x = 0 := Finsupp.single_eq_of_ne hx
          have h2 : (e.1.mapDomain embIns) x = e.1 ⟨x.1, hxB⟩ := by
            have heq : x = embIns ⟨x.1, hxB⟩ := rfl
            conv_lhs => rw [heq]
            exact Finsupp.mapDomain_apply hembIns_inj _ _
          simp [h1, h2, e.2]⟩
  have hlift_rest : ∀ e : PExp p (insert y B),
      liftExp ⟨e.1 yElem, e.2 yElem⟩ (restExp e) = e := by
    intro e
    apply Subtype.ext
    ext x
    by_cases hx : x = yElem
    · subst hx
      simp [liftExp, hmap_yElem (restExp e)]
    · have hxB : x.1 ∈ B := by
        rcases x.2 with hxy | hxB
        · exact absurd (Subtype.ext hxy) hx
        · exact hxB
      have h1 : Finsupp.single yElem (e.1 yElem) x = 0 := Finsupp.single_eq_of_ne hx
      have heq : x = embIns ⟨x.1, hxB⟩ := rfl
      have h2 : ((restExp e).1.mapDomain embIns) x = (restExp e).1 ⟨x.1, hxB⟩ := by
        conv_lhs => rw [heq]
        exact Finsupp.mapDomain_apply hembIns_inj _ _
      simp only [liftExp, Finsupp.add_apply, h1, h2, zero_add, restExp, Finsupp.comapDomain_apply]
      rw [← heq]
  have hlift_inj : ∀ j₁ j₂ e₁ e₂, liftExp j₁ e₁ = liftExp j₂ e₂ → j₁ = j₂ ∧ e₁ = e₂ := by
    intro j₁ j₂ e₁ e₂ h
    have hval := congrArg Subtype.val h
    have hj : j₁ = j₂ := by
      apply Fin.ext
      have := DFunLike.congr_fun hval yElem
      simpa [liftExp, hmap_yElem] using this
    refine ⟨hj, ?_⟩
    apply Subtype.ext
    ext b
    have := DFunLike.congr_fun hval (embIns b)
    simpa [liftExp, Finsupp.single_eq_of_ne (hne_emb b), Finsupp.mapDomain_apply hembIns_inj] using this
  have hmonVal_lift : ∀ (j : Fin p) (e : PExp p B),
      monVal (liftExp j e).1 = y ^ j.1 * monVal e.1 := by
    intro j e
    dsimp only [liftExp]
    rw [monVal_add, monVal_single, monVal_mapDomain embIns (fun _ => rfl)]
  let slice : Fin p → (PExp p B →₀ k) := fun j =>
    c.comapDomain (liftExp j) (Set.injOn_of_injective fun e₁ e₂ h => (hlift_inj j j e₁ e₂ h).2)
  let P : Polynomial F := ∑ j : Fin p, Polynomial.C (⟨pEval p B (slice j), ⟨slice j, rfl⟩⟩ : F) * Polynomial.X ^ j.1
  have hP_eval : (P.map F.subtype).eval y = pEval p (insert y B) c := by
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    have hterm : ∀ j : Fin p,
        ((Polynomial.C (⟨pEval p B (slice j), ⟨slice j, rfl⟩⟩ : F) * Polynomial.X ^ j.1).map F.subtype).eval y =
          pEval p B (slice j) * y ^ j.1 := by
      intro j
      simp
    simp_rw [hterm]
    have hsum_slice : ∀ j : Fin p,
        pEval p B (slice j) * y ^ j.1 =
          ∑ e ∈ c.support with e.1 yElem = j.1, c e ^ p * monVal e.1 := by
      intro j
      rw [pEval, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_bij (fun e _ => liftExp j e) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter]
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at he
        refine ⟨Finsupp.mem_support_iff.mpr he, ?_⟩
        simp [liftExp, hmap_yElem e]
      · intro e₁ _ e₂ _ h; exact (hlift_inj j j e₁ e₂ h).2
      · intro e he
        rw [Finset.mem_filter] at he
        refine ⟨restExp e, ?_, ?_⟩
        · rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          have heq : liftExp j (restExp e) = e := by
            have hj : j = ⟨e.1 yElem, e.2 yElem⟩ := Fin.ext he.2.symm
            rw [hj]; exact hlift_rest e
          rw [heq]
          exact Finsupp.mem_support_iff.mp he.1
        · have hj : j = ⟨e.1 yElem, e.2 yElem⟩ := Fin.ext he.2.symm
          rw [hj]; exact hlift_rest e
      · intro e _
        rw [Finsupp.comapDomain_apply, hmonVal_lift]
        ring
    simp_rw [hsum_slice]
    rw [pEval, Finsupp.sum]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := c.support) (t := Finset.univ)
      (g := fun e : PExp p (insert y B) => (⟨e.1 yElem, e.2 yElem⟩ : Fin p))
      (f := fun e => c e ^ p * monVal e.1) (fun _ _ => Finset.mem_univ _)
    rw [← hpart]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp [Fin.ext_iff]
  have hP0 : P = 0 := by
    by_contra hPne
    have hPdeg : P.natDegree < p := by
      have hle : P.natDegree ≤ p - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        dsimp only [P]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : m ≠ j.1 := by have := j.2; omega
        simp [hne]
      have := hp.out.pos
      omega
    have hProot : (P.map F.subtype).eval y = 0 := by rw [hP_eval, hc]
    exact no_nonzero_poly_lt_p F (pow_p_mem_pSpanSubfield B) hy P hPne hPdeg hProot
  ext e
  have hcoeff_j : ∀ j : Fin p, P.coeff j.1 = ⟨pEval p B (slice j), ⟨slice j, rfl⟩⟩ := by
    intro j
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have hne' : j.1 ≠ j'.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hslice0 : ∀ j : Fin p, slice j = 0 := by
    intro j
    have h1 : P.coeff j.1 = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [hcoeff_j j] at h1
    have h2 : pEval p B (slice j) = 0 := congrArg Subtype.val h1
    exact (pEval_injective_iff B).mp hB _ h2
  let j : Fin p := ⟨e.1 yElem, e.2 yElem⟩
  have h0 := DFunLike.congr_fun (hslice0 j) (restExp e)
  rw [Finsupp.comapDomain_apply, hlift_rest e] at h0
  exact h0

lemma exists_isPBasis : ∃ B : Set k, IsPBasis p B := by
  classical
  let S : Set (Set k) := { B : Set k | Function.Injective (pEval p B) }
  have hempty : (∅ : Set k) ∈ S := by
    change Function.Injective (pEval p (∅ : Set k))
    rw [pEval_injective_iff]
    intro c hc
    let e0 : PExp p (∅ : Set k) := ⟨0, fun b => b.2.elim⟩
    have hsub : ∀ e : PExp p (∅ : Set k), e = e0 := by
      intro e; apply Subtype.ext; ext b; exact b.2.elim
    have hc_eq : pEval p (∅ : Set k) c = (c e0) ^ p := by
      rw [pEval, Finsupp.sum]
      by_cases hmem : e0 ∈ c.support
      · rw [Finset.sum_eq_single e0]
        · simp [e0, monVal_zero]
        · intro e _ hne; exact absurd (hsub e) hne
        · intro h; exact absurd hmem h
      · have h0 : c e0 = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [h0, zero_pow hp.out.ne_zero]
        refine Finset.sum_eq_zero fun e he => ?_
        exact absurd (hsub e ▸ he) hmem
    rw [hc_eq] at hc
    have hce0 : c e0 = 0 := eq_zero_of_pow_eq_zero hc
    ext e
    rw [hsub e]
    exact hce0
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ s ∈ C, s ⊆ ub := by
    intro C hCS hCchain hCne
    refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    change Function.Injective (pEval p (⋃₀ C))
    rw [pEval_injective_iff]
    intro c hc
    let finSet : Finset k := c.support.biUnion fun e => e.1.support.image Subtype.val
    have hfin_sub : (finSet : Set k) ⊆ ⋃₀ C := by
      intro x hx
      simp only [Finset.mem_coe, finSet, Finset.mem_biUnion, Finset.mem_image] at hx
      rcases hx with ⟨e, _, b, _, rfl⟩
      exact b.2
    have hexB : ∀ F : Finset k, (F : Set k) ⊆ ⋃₀ C → ∃ B ∈ C, (F : Set k) ⊆ B := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        rcases hCne with ⟨B, hB⟩
        exact ⟨B, hB, by simp⟩
      | insert a F ha ih =>
        intro hsub
        have haU : a ∈ ⋃₀ C := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
        rcases Set.mem_sUnion.mp haU with ⟨B₁, hB₁C, haB₁⟩
        obtain ⟨B₂, hB₂C, hFB₂⟩ := ih (Set.Subset.trans (by simp) hsub)
        rcases hCchain.total hB₁C hB₂C with h12 | h21
        · refine ⟨B₂, hB₂C, ?_⟩
          intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hxF
          · exact h12 haB₁
          · exact hFB₂ hxF
        · refine ⟨B₁, hB₁C, ?_⟩
          intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hxF
          · exact haB₁
          · exact h21 (hFB₂ hxF)
    obtain ⟨B, hBC, hfinB⟩ := hexB finSet hfin_sub
    have hBinj : Function.Injective (pEval p B) := hCS hBC
    have hBU : B ⊆ ⋃₀ C := Set.subset_sUnion_of_mem hBC
    let emb : B → (⋃₀ C : Set k) := fun b => ⟨b.1, hBU b.2⟩
    have hemb_inj : Function.Injective emb :=
      fun b₁ b₂ h => Subtype.ext (congrArg (Subtype.val : (⋃₀ C : Set k) → k) h)
    let mapExp : PExp p B → PExp p (⋃₀ C) := fun e =>
      ⟨e.1.mapDomain emb, fun x => by
        by_cases hx : ∃ b : B, emb b = x
        · rcases hx with ⟨b, rfl⟩
          rw [Finsupp.mapDomain_apply hemb_inj]
          exact e.2 b
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hx]
          exact hp.out.pos⟩
    have hmapExp_inj : Function.Injective mapExp := by
      intro e₁ e₂ h
      apply Subtype.ext
      exact Finsupp.mapDomain_injective hemb_inj (congrArg Subtype.val h)
    let cB : PExp p B →₀ k := c.comapDomain mapExp (Set.injOn_of_injective hmapExp_inj)
    have hmem_range : ∀ e ∈ c.support, ∃ eB : PExp p B, mapExp eB = e := by
      intro e he
      let eB : PExp p B :=
        ⟨e.1.comapDomain emb (Set.injOn_of_injective hemb_inj),
          fun b => by simpa [Finsupp.comapDomain_apply] using e.2 (emb b)⟩
      refine ⟨eB, ?_⟩
      apply Subtype.ext
      ext x
      by_cases hx : x ∈ e.1.support
      · have hxfin : x.1 ∈ finSet := by
          simp only [finSet, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨e, he, x, hx, rfl⟩
        have hxB : x.1 ∈ B := hfinB (Finset.mem_coe.mpr hxfin)
        have heq : x = emb ⟨x.1, hxB⟩ := rfl
        rw [heq, Finsupp.mapDomain_apply hemb_inj]
        simp [eB, Finsupp.comapDomain_apply]
      · have hx0 : e.1 x = 0 := Finsupp.notMem_support_iff.mp hx
        rw [hx0]
        by_cases hxr : ∃ b : B, emb b = x
        · rcases hxr with ⟨b, rfl⟩
          rw [Finsupp.mapDomain_apply hemb_inj]
          simpa [eB, Finsupp.comapDomain_apply] using hx0
        · exact Finsupp.mapDomain_of_notMem_range _ _ hxr
    have heq_eval : pEval p B cB = pEval p (⋃₀ C) c := by
      rw [pEval, pEval, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_bij (fun eB _ => mapExp eB) ?_ ?_ ?_ ?_
      · intro eB heB
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at heB
        exact Finsupp.mem_support_iff.mpr heB
      · intro e₁ _ e₂ _ h; exact hmapExp_inj h
      · intro e he
        obtain ⟨eB, rfl⟩ := hmem_range e he
        refine ⟨eB, ?_, rfl⟩
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
        exact Finsupp.mem_support_iff.mp he
      · intro eB _
        rw [Finsupp.comapDomain_apply]
        congr 1
        exact (monVal_mapDomain emb (fun _ => rfl) eB.1).symm
    have hcB0 : cB = 0 := (pEval_injective_iff B).mp hBinj _ (heq_eval.trans hc)
    ext e
    by_cases he : e ∈ c.support
    · obtain ⟨eB, rfl⟩ := hmem_range e he
      have h0 := DFunLike.congr_fun hcB0 eB
      simpa [cB, Finsupp.comapDomain_apply] using h0
    · exact Finsupp.notMem_support_iff.mp he
  obtain ⟨B, _, hBmax⟩ := zorn_subset_nonempty S hchain ∅ hempty
  refine ⟨B, hBmax.prop, ?_⟩
  intro y
  by_contra hy
  have hyF : y ∉ pSpanSubfield p k B := hy
  have hins : insert y B ∈ S := isPIndep_insert hBmax.prop hyF
  have hle : insert y B ⊆ B := hBmax.le_of_ge hins (Set.subset_insert y B)
  have hyB : y ∈ B := hle (Set.mem_insert y B)
  exact hyF (subset_pSpanSubfield B hyB)

lemma pEvalPow_bijective {B : Set k} (hB : IsPBasis p B) :
    ∀ n : ℕ, Function.Bijective (pEvalPow p B n) := by
  classical
  intro n
  induction n with
  | zero =>
    let e0 : PExpPow p B 0 := ⟨0, fun _ => by simp⟩
    have hsub : ∀ e : PExpPow p B 0, e = e0 := by
      intro e; apply Subtype.ext; ext b; have := e.2 b; simp at this; exact this
    have heval : ∀ c : PExpPow p B 0 →₀ k, pEvalPow p B 0 c = c e0 := by
      intro c
      rw [pEvalPow, Finsupp.sum]
      by_cases hmem : e0 ∈ c.support
      · rw [Finset.sum_eq_single e0]
        · simp [e0, monVal_zero]
        · intro e _ hne; exact absurd (hsub e) hne
        · intro h; exact absurd hmem h
      · have h0 : c e0 = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [h0]
        refine Finset.sum_eq_zero fun e he => absurd (hsub e ▸ he) hmem
    constructor
    · intro c₁ c₂ h
      rw [heval, heval] at h
      ext e; rw [hsub e]; exact h
    · intro x
      refine ⟨Finsupp.single e0 x, ?_⟩
      rw [heval, Finsupp.single_eq_same]
  | succ n ih =>
    let eLo : PExpPow p B (n + 1) → PExp p B := fun e =>
      ⟨e.1.mapRange (· % p) (Nat.zero_mod p), fun b => by
        simp [Nat.mod_lt _ hp.out.pos]⟩
    let eHi : PExpPow p B (n + 1) → PExpPow p B n := fun e =>
      ⟨e.1.mapRange (· / p) (Nat.zero_div p), fun b => by
        simp only [Finsupp.mapRange_apply]
        have h : e.1 b < p * p ^ n := by simpa [pow_succ'] using e.2 b
        exact Nat.div_lt_of_lt_mul h⟩
    let combine : PExp p B → PExpPow p B n → PExpPow p B (n + 1) := fun r q =>
      ⟨p • q.1 + r.1, fun b => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have hr := r.2 b
        have hq := q.2 b
        have h1 : p * q.1 b + r.1 b < p * (q.1 b + 1) := by rw [mul_add, mul_one]; omega
        have h2 : p * (q.1 b + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p hq
        rw [pow_succ']
        exact lt_of_lt_of_le h1 h2⟩
    have hcomb_lo : ∀ r q, eLo (combine r q) = r := by
      intro r q
      apply Subtype.ext; ext b
      simp [eLo, combine, Nat.mod_eq_of_lt (r.2 b)]
    have hcomb_hi : ∀ r q, eHi (combine r q) = q := by
      intro r q
      apply Subtype.ext; ext b
      simp [eHi, combine, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (r.2 b)]
    have hcomb_inv : ∀ e, combine (eLo e) (eHi e) = e := by
      intro e
      apply Subtype.ext; ext b
      simp only [combine, eLo, eHi, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.div_add_mod (e.1 b) p
    have hcomb_inj : ∀ r, Function.Injective (combine r) := by
      intro r q₁ q₂ h
      have := congrArg eHi h
      rwa [hcomb_hi, hcomb_hi] at this
    have hmon_comb : ∀ r q, monVal (combine r q).1 = (monVal q.1) ^ p * monVal r.1 := by
      intro r q
      dsimp only [combine]
      rw [monVal_add, monVal_smul]
    constructor
    · rw [pEvalPow_injective_iff]
      intro c hc
      let S : Finset (PExp p B) := c.support.image eLo
      let d : PExp p B →₀ k :=
        Finsupp.onFinset S
          (fun r => ∑ e ∈ c.support with eLo e = r, c e ^ (p ^ n) * monVal (eHi e).1)
          (fun r hr => by
            by_contra hnot
            apply hr
            refine Finset.sum_eq_zero fun e he => ?_
            rw [Finset.mem_filter] at he
            exact absurd (Finset.mem_image.mpr ⟨e, he.1, he.2⟩) hnot)
      have hd_eval : pEval p B d = pEvalPow p B (n + 1) c := by
        rw [pEval, Finsupp.sum]
        have hsub : d.support ⊆ S := by
          intro r hr
          rw [Finsupp.mem_support_iff] at hr
          by_contra hnot
          apply hr
          simp only [d, Finsupp.onFinset_apply]
          refine Finset.sum_eq_zero fun e he => ?_
          rw [Finset.mem_filter] at he
          exact absurd (Finset.mem_image.mpr ⟨e, he.1, he.2⟩) hnot
        rw [Finset.sum_subset hsub (fun r _ hr => by
          rw [Finsupp.notMem_support_iff.mp hr, zero_pow hp.out.ne_zero, zero_mul])]
        have hterm : ∀ r ∈ S, d r ^ p * monVal r.1 =
            ∑ e ∈ c.support with eLo e = r, c e ^ (p ^ (n + 1)) * monVal e.1 := by
          intro r _
          simp only [d, Finsupp.onFinset_apply]
          rw [sum_pow_char, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he
          rw [mul_pow, ← pow_mul, ← pow_succ, mul_assoc, ← hmon_comb r (eHi e),
            ← he.2, hcomb_inv]
        rw [Finset.sum_congr rfl hterm]
        rw [pEvalPow, Finsupp.sum]
        exact Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem eLo he) _
      have hd0 : d = 0 := (pEval_injective_iff B).mp hB.1 _ (hd_eval.trans hc)
      ext e
      let r := eLo e
      let cr : PExpPow p B n →₀ k := c.comapDomain (combine r) (Set.injOn_of_injective (hcomb_inj r))
      have hcr_eval : pEvalPow p B n cr = d r := by
        simp only [d, Finsupp.onFinset_apply]
        rw [pEvalPow, Finsupp.sum]
        refine Finset.sum_bij (fun q _ => combine r q) ?_ ?_ ?_ ?_
        · intro q hq
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hq
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hq, hcomb_lo r q⟩
        · intro q₁ _ q₂ _ h; exact hcomb_inj r h
        · intro e' he'
          rw [Finset.mem_filter] at he'
          refine ⟨eHi e', ?_, ?_⟩
          · rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, ← he'.2, hcomb_inv]
            exact Finsupp.mem_support_iff.mp he'.1
          · rw [← he'.2, hcomb_inv]
        · intro q _
          rw [Finsupp.comapDomain_apply, hcomb_hi]
      have hcr0 : cr = 0 :=
        (pEvalPow_injective_iff B n).mp ih.1 _ (by rw [hcr_eval, hd0]; rfl)
      have h0 := DFunLike.congr_fun hcr0 (eHi e)
      simpa [cr, Finsupp.comapDomain_apply, r, hcomb_inv] using h0
    · intro x
      obtain ⟨d, hd⟩ := hB.2 x
      choose g hg using fun r : PExp p B => ih.2 (d r)
      let c : PExpPow p B (n + 1) →₀ k :=
        d.sum fun r _ => (g r).mapDomain (combine r)
      refine ⟨c, ?_⟩
      have hsum_eval : ∀ (s : Finset (PExp p B)) (f : PExp p B → (PExpPow p B (n + 1) →₀ k)),
          pEvalPow p B (n + 1) (∑ r ∈ s, f r) = ∑ r ∈ s, pEvalPow p B (n + 1) (f r) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [pEvalPow_zero]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, pEvalPow_add, Finset.sum_insert ha, ihs]
      dsimp only [c]
      rw [Finsupp.sum, hsum_eval]
      have hterm : ∀ r ∈ d.support,
          pEvalPow p B (n + 1) ((g r).mapDomain (combine r)) = d r ^ p * monVal r.1 := by
        intro r _
        rw [pEvalPow, Finsupp.sum_mapDomain_index (fun _ => by simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)])
          (fun _ a b => by rw [add_pow_char_pow, add_mul])]
        rw [← hg r, pEvalPow, Finsupp.sum, Finsupp.sum, sum_pow_char, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ, mul_assoc, hmon_comb]
      rw [Finset.sum_congr rfl hterm]
      exact hd

end PBasis

section CohenConstruction

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]

lemma wittFrobImage_zero : wittFrobImage p k 0 = ⊤ := by
  ext w
  simp only [wittFrobImage, RingHom.mem_range, Subring.mem_top, iff_true]
  refine ⟨w, ?_⟩
  ext m
  simp

lemma cohenApprox_zero (B : Set k) : cohenApprox p k B 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact Subring.subset_closure (Set.mem_union_left _ (by rw [wittFrobImage_zero]; trivial))

lemma wittFrobImage_antitone {m n : ℕ} (hmn : m ≤ n) :
    wittFrobImage p k n ≤ wittFrobImage p k m := by
  rintro w ⟨u, rfl⟩
  refine ⟨WittVector.map (iterateFrobenius k p (n - m)) u, ?_⟩
  ext r
  simp only [WittVector.map_coeff, iterateFrobenius_def, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel hmn]

lemma cohenApprox_antitone (B : Set k) {m n : ℕ} (hmn : m ≤ n) :
    cohenApprox p k B n ≤ cohenApprox p k B m := by
  apply Subring.closure_mono
  exact Set.union_subset_union_left _ (wittFrobImage_antitone hmn)

lemma teichmuller_monVal_mem_cohenApprox (B : Set k) (n : ℕ) (e : B →₀ ℕ) :
    WittVector.teichmuller p (monVal e) ∈ cohenApprox p k B n := by
  induction e using Finsupp.induction with
  | zero =>
    rw [monVal_zero, map_one]
    exact one_mem _
  | single_add b r e hb hr ih =>
    rw [monVal_add, monVal_single, map_mul, map_pow]
    refine mul_mem (pow_mem ?_ r) ih
    exact Subring.subset_closure (Set.mem_union_right _ ⟨b.1, b.2, rfl⟩)

lemma mem_cohenApprox_iff (B : Set k) (n : ℕ) (x : WittVector p k) :
    x ∈ cohenApprox p k B n ↔
      ∃ c : PExpPow p B n →₀ WittVector p k,
        (∀ e, c e ∈ wittFrobImage p k n) ∧
        x = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1) := by
  classical
  constructor
  · let M : Subring (WittVector p k) :=
      { carrier := { y | ∃ c : PExpPow p B n →₀ WittVector p k,
          (∀ e, c e ∈ wittFrobImage p k n) ∧
          y = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1) }
        zero_mem' := ⟨0, fun _ => zero_mem _, by simp⟩
        one_mem' :=
          ⟨Finsupp.single ⟨0, fun _ => pow_pos hp.out.pos n⟩ 1,
            fun e => by
              by_cases h : e = ⟨0, fun _ => pow_pos hp.out.pos n⟩
              · subst h; simp [one_mem]
              · simp [Finsupp.single_eq_of_ne h, zero_mem],
            by rw [Finsupp.sum_single_index (zero_mul _), one_mul, monVal_zero, map_one]⟩
        add_mem' := by
          rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
          refine ⟨c₁ + c₂, fun e => add_mem (hc₁ e) (hc₂ e), ?_⟩
          exact (Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm
        neg_mem' := by
          rintro _ ⟨c, hc, rfl⟩
          refine ⟨-c, fun e => neg_mem (hc e), ?_⟩
          have h := Finsupp.sum_add_index' (f := c) (g := -c)
            (h := fun (e : PExpPow p B n) (w : WittVector p k) => w * WittVector.teichmuller p (monVal e.1))
            (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
          rw [add_neg_cancel, Finsupp.sum_zero_index] at h
          exact (eq_neg_of_add_eq_zero_right h.symm).symm
        mul_mem' := by
          have hsingle : ∀ (e₁ e₂ : PExpPow p B n) (w₁ w₂ : WittVector p k),
              w₁ ∈ wittFrobImage p k n → w₂ ∈ wittFrobImage p k n →
              ∃ c : PExpPow p B n →₀ WittVector p k,
                (∀ e, c e ∈ wittFrobImage p k n) ∧
                (w₁ * WittVector.teichmuller p (monVal e₁.1)) *
                  (w₂ * WittVector.teichmuller p (monVal e₂.1)) =
                  c.sum fun e w => w * WittVector.teichmuller p (monVal e.1) := by
            intro e₁ e₂ w₁ w₂ hw₁ hw₂
            let q : B →₀ ℕ := (e₁.1 + e₂.1).mapRange (· / p ^ n) (Nat.zero_div _)
            let r : PExpPow p B n := ⟨(e₁.1 + e₂.1).mapRange (· % p ^ n) (Nat.zero_mod _),
              fun b => by simp [Nat.mod_lt _ (pow_pos hp.out.pos n)]⟩
            have hdecomp : e₁.1 + e₂.1 = (p ^ n) • q + r.1 := by
              ext b
              simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
                smul_eq_mul, q, r]
              exact (Nat.div_add_mod _ (p ^ n)).symm
            have hq_mem : WittVector.teichmuller p ((monVal q) ^ (p ^ n)) ∈ wittFrobImage p k n := by
              refine ⟨WittVector.teichmuller p (monVal q), ?_⟩
              rw [WittVector.map_teichmuller, iterateFrobenius_def]
            let w' := w₁ * w₂ * WittVector.teichmuller p ((monVal q) ^ (p ^ n))
            have hw' : w' ∈ wittFrobImage p k n := mul_mem (mul_mem hw₁ hw₂) hq_mem
            refine ⟨Finsupp.single r w', fun e => ?_, ?_⟩
            · by_cases h : e = r
              · subst h; simpa using hw'
              · simp [Finsupp.single_eq_of_ne h, zero_mem]
            · rw [Finsupp.sum_single_index (zero_mul _)]
              dsimp only [w']
              have hmul_t : WittVector.teichmuller p (monVal e₁.1) *
                  WittVector.teichmuller p (monVal e₂.1) =
                  WittVector.teichmuller p ((monVal q) ^ (p ^ n)) *
                    WittVector.teichmuller p (monVal r.1) := by
                rw [← map_mul, ← monVal_add, hdecomp, monVal_add, monVal_smul, map_mul]
              calc
                (w₁ * WittVector.teichmuller p (monVal e₁.1)) *
                    (w₂ * WittVector.teichmuller p (monVal e₂.1))
                  = (w₁ * w₂) * (WittVector.teichmuller p (monVal e₁.1) *
                      WittVector.teichmuller p (monVal e₂.1)) := by ring
                _ = (w₁ * w₂) * (WittVector.teichmuller p ((monVal q) ^ (p ^ n)) *
                      WittVector.teichmuller p (monVal r.1)) := by rw [hmul_t]
                _ = w₁ * w₂ * WittVector.teichmuller p ((monVal q) ^ (p ^ n)) *
                      WittVector.teichmuller p (monVal r.1) := by ring
          have haddM : ∀ {u v : WittVector p k},
              (∃ c : PExpPow p B n →₀ WittVector p k, (∀ e, c e ∈ wittFrobImage p k n) ∧
                u = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1)) →
              (∃ c : PExpPow p B n →₀ WittVector p k, (∀ e, c e ∈ wittFrobImage p k n) ∧
                v = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1)) →
              ∃ c : PExpPow p B n →₀ WittVector p k, (∀ e, c e ∈ wittFrobImage p k n) ∧
                u + v = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1) := by
            rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
            exact ⟨c₁ + c₂, fun e => add_mem (hc₁ e) (hc₂ e),
              (Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm⟩
          rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
          rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
          refine Finset.sum_induction _ (fun y => ∃ c : PExpPow p B n →₀ WittVector p k,
              (∀ e, c e ∈ wittFrobImage p k n) ∧
              y = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1))
            (fun _ _ => haddM) ⟨0, fun _ => zero_mem _, by simp⟩ ?_
          intro e₁ _
          rw [Finset.mul_sum]
          refine Finset.sum_induction _ (fun y => ∃ c : PExpPow p B n →₀ WittVector p k,
              (∀ e, c e ∈ wittFrobImage p k n) ∧
              y = c.sum fun e w => w * WittVector.teichmuller p (monVal e.1))
            (fun _ _ => haddM) ⟨0, fun _ => zero_mem _, by simp⟩ ?_
          intro e₂ _
          exact hsingle e₁ e₂ (c₁ e₁) (c₂ e₂) (hc₁ e₁) (hc₂ e₂) }
    have hle : cohenApprox p k B n ≤ M := by
      rw [cohenApprox, Subring.closure_le]
      rintro y (hy | ⟨b, hb, rfl⟩)
      · refine ⟨Finsupp.single ⟨0, fun _ => pow_pos hp.out.pos n⟩ y, fun e => ?_, ?_⟩
        · by_cases h : e = ⟨0, fun _ => pow_pos hp.out.pos n⟩
          · subst h; simpa using hy
          · simp [Finsupp.single_eq_of_ne h, zero_mem]
        · rw [Finsupp.sum_single_index (zero_mul _), monVal_zero, map_one, mul_one]
      · cases n with
        | zero =>
          have hmem : WittVector.teichmuller p b ∈ wittFrobImage p k 0 := by
            rw [wittFrobImage_zero]; trivial
          refine ⟨Finsupp.single ⟨0, fun _ => by simp⟩ (WittVector.teichmuller p b), fun e => ?_, ?_⟩
          · by_cases h : e = ⟨0, fun _ => by simp⟩
            · subst h; rw [Finsupp.single_eq_same]; exact hmem
            · rw [Finsupp.single_eq_of_ne h]; exact zero_mem _
          · rw [Finsupp.sum_single_index (zero_mul _), monVal_zero, map_one, mul_one]
        | succ n' =>
          have h1lt : 1 < p ^ (n' + 1) := by
            have := Nat.one_lt_pow (Nat.succ_ne_zero n') hp.out.one_lt
            exact this
          let e₁ : PExpPow p B (n' + 1) := ⟨Finsupp.single ⟨b, hb⟩ 1, fun b' => by
            by_cases h : b' = ⟨b, hb⟩
            · subst h; simpa using h1lt
            · simp [Finsupp.single_eq_of_ne h, pow_pos hp.out.pos]⟩
          refine ⟨Finsupp.single e₁ 1, fun e => ?_, ?_⟩
          · by_cases h : e = e₁
            · subst h; simp [one_mem]
            · simp [Finsupp.single_eq_of_ne h, zero_mem]
          · rw [Finsupp.sum_single_index (zero_mul _), one_mul, monVal_single, pow_one]
    exact fun hx => hle hx
  · rintro ⟨c, hc, rfl⟩
    rw [Finsupp.sum]
    refine sum_mem fun e _ => mul_mem ?_ (teichmuller_monVal_mem_cohenApprox B n e.1)
    exact Subring.subset_closure (Set.mem_union_left _ (hc e))

lemma p_mul_mem_wittFrobImage (n : ℕ) {w : WittVector p k} (hw : w ∈ wittFrobImage p k n) :
    (p : WittVector p k) * w ∈ wittFrobImage p k (n + 1) := by
  rcases hw with ⟨u, rfl⟩
  refine ⟨WittVector.verschiebung u, ?_⟩
  ext m
  cases m with
  | zero =>
    rw [WittVector.map_coeff, WittVector.verschiebung_coeff_zero, map_zero, mul_comm,
      WittVector.mul_charP_coeff_zero]
  | succ m =>
    rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ, mul_comm,
      WittVector.mul_charP_coeff_succ, WittVector.map_coeff, iterateFrobenius_def,
      iterateFrobenius_def, pow_succ, pow_mul]

lemma p_mul_mem_cohenApprox (B : Set k) (n : ℕ) {y : WittVector p k}
    (hy : y ∈ cohenApprox p k B n) :
    (p : WittVector p k) * y ∈ cohenApprox p k B (n + 1) := by
  obtain ⟨c, hc, rfl⟩ := (mem_cohenApprox_iff B n y).mp hy
  rw [Finsupp.sum, Finset.mul_sum]
  refine sum_mem fun e _ => ?_
  rw [← mul_assoc]
  exact mul_mem
    (Subring.subset_closure (Set.mem_union_left _ (p_mul_mem_wittFrobImage n (hc e))))
    (teichmuller_monVal_mem_cohenApprox B (n + 1) e.1)

lemma pow_p_mul_mem_cohenApprox (B : Set k) :
    ∀ (n : ℕ) (z : WittVector p k), (p : WittVector p k) ^ n * z ∈ cohenApprox p k B n := by
  intro n
  induction n with
  | zero =>
    intro z; rw [pow_zero, one_mul, cohenApprox_zero]; trivial
  | succ n ih =>
    intro z
    rw [pow_succ', mul_assoc]
    exact p_mul_mem_cohenApprox B n (ih z)

lemma exists_p_mul_of_mem_cohenApprox_coeff_zero {B : Set k} (hB : IsPBasis p B)
    (n : ℕ) {x : WittVector p k} (hx : x ∈ cohenApprox p k B (n + 1)) (hx0 : x.coeff 0 = 0) :
    ∃ y ∈ cohenApprox p k B n, x = (p : WittVector p k) * y := by
  classical
  obtain ⟨c, hc, rfl⟩ := (mem_cohenApprox_iff B (n + 1) x).mp hx
  choose u hu using hc
  let d : PExpPow p B (n + 1) →₀ k :=
    Finsupp.onFinset c.support (fun e => (u e).coeff 0) (fun e he => by
      by_contra hnot
      have hc0 : c e = 0 := Finsupp.notMem_support_iff.mp hnot
      have hu0 : WittVector.map (iterateFrobenius k p (n + 1)) (u e) = 0 := (hu e).trans hc0
      have h0 : ((u e).coeff 0) ^ (p ^ (n + 1)) = 0 := by
        have := congrArg (fun w : WittVector p k => w.coeff 0) hu0
        simpa [WittVector.map_coeff, iterateFrobenius_def] using this
      exact he (eq_zero_of_pow_eq_zero h0))
  have hd_eval : pEvalPow p B (n + 1) d = 0 := by
    have hcoeff0 :
        (WittVector.constantCoeff (p := p) (R := k))
          (c.sum fun e w => w * WittVector.teichmuller p (monVal e.1)) = 0 := hx0
    rw [Finsupp.sum, map_sum] at hcoeff0
    rw [pEvalPow, Finsupp.sum]
    have hsub : d.support ⊆ c.support := by
      intro e he
      rw [Finsupp.mem_support_iff] at he
      by_contra hnot
      have hc0 : c e = 0 := Finsupp.notMem_support_iff.mp hnot
      have hu0 : WittVector.map (iterateFrobenius k p (n + 1)) (u e) = 0 := (hu e).trans hc0
      have h0 : ((u e).coeff 0) ^ (p ^ (n + 1)) = 0 := by
        have := congrArg (fun w : WittVector p k => w.coeff 0) hu0
        simpa [WittVector.map_coeff, iterateFrobenius_def] using this
      exact he (by simpa [d, Finsupp.onFinset_apply] using eq_zero_of_pow_eq_zero h0)
    rw [Finset.sum_subset hsub (fun e _ he => by
      rw [Finsupp.notMem_support_iff.mp he, zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_mul])]
    rw [← hcoeff0]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, ← hu e, WittVector.map_coeff, iterateFrobenius_def]
    simp [d, Finsupp.onFinset_apply]
  have hd0 : d = 0 := (pEvalPow_injective_iff B (n + 1)).mp (pEvalPow_bijective hB (n + 1)).1 _ hd_eval
  have hu0 : ∀ e, (u e).coeff 0 = 0 := by
    intro e
    have h := DFunLike.congr_fun hd0 e
    simpa [d, Finsupp.onFinset_apply] using h
  let v : PExpPow p B (n + 1) → WittVector p k := fun e =>
    WittVector.map (iterateFrobenius k p n) ((u e).shift 1)
  have hce : ∀ e, c e = (p : WittVector p k) * v e := by
    intro e
    rw [← hu e]
    ext m
    cases m with
    | zero =>
      rw [WittVector.map_coeff, hu0 e, map_zero, mul_comm, WittVector.mul_charP_coeff_zero]
    | succ m =>
      rw [WittVector.map_coeff, mul_comm, WittVector.mul_charP_coeff_succ,
        WittVector.map_coeff, WittVector.shift_coeff, iterateFrobenius_def,
        iterateFrobenius_def, pow_succ, pow_mul, add_comm 1 m]
  let y : WittVector p k := ∑ e ∈ c.support, v e * WittVector.teichmuller p (monVal e.1)
  refine ⟨y, ?_, ?_⟩
  · refine sum_mem fun e _ => mul_mem ?_ (teichmuller_monVal_mem_cohenApprox B n e.1)
    exact Subring.subset_closure (Set.mem_union_left _ ⟨(u e).shift 1, rfl⟩)
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hce e, mul_assoc]

lemma constantCoeff_surj_cohenApprox {B : Set k} (hB : IsPBasis p B) (n : ℕ) (a : k) :
    ∃ x ∈ cohenApprox p k B n, x.coeff 0 = a := by
  obtain ⟨c, hc⟩ := (pEvalPow_bijective hB n).2 a
  let x : WittVector p k :=
    c.sum fun e r =>
      WittVector.teichmuller p (r ^ (p ^ n)) * WittVector.teichmuller p (monVal e.1)
  refine ⟨x, ?_, ?_⟩
  · dsimp only [x]
    rw [Finsupp.sum]
    refine sum_mem fun e _ => mul_mem ?_ (teichmuller_monVal_mem_cohenApprox B n e.1)
    refine Subring.subset_closure (Set.mem_union_left _ ⟨WittVector.teichmuller p (c e), ?_⟩)
    rw [WittVector.map_teichmuller, iterateFrobenius_def]
  · change (WittVector.constantCoeff (p := p) (R := k)) x = a
    dsimp only [x]
    rw [Finsupp.sum, map_sum, ← hc, pEvalPow, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]

lemma cohenApprox_lift_step {B : Set k} (hB : IsPBasis p B) :
    ∀ (n : ℕ) (x : WittVector p k), x ∈ cohenApprox p k B n →
      ∃ x' ∈ cohenApprox p k B (n + 1), ∃ z : WittVector p k,
        x' - x = (p : WittVector p k) ^ n * z := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact ⟨0, zero_mem _, -x, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨u, hu, hu0⟩ := constantCoeff_surj_cohenApprox hB (n + 2) (x.coeff 0)
    have hux_mem : u - x ∈ cohenApprox p k B (n + 1) :=
      sub_mem (cohenApprox_antitone B (Nat.le_succ _) hu) hx
    have hux0 : (u - x).coeff 0 = 0 := by
      change (WittVector.constantCoeff (p := p) (R := k)) (u - x) = 0
      rw [map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, hu0, sub_self]
    obtain ⟨y, hy, hxy⟩ := exists_p_mul_of_mem_cohenApprox_coeff_zero hB n hux_mem hux0
    obtain ⟨y', hy', z, hzy⟩ := ih y hy
    refine ⟨u - (p : WittVector p k) * y',
      sub_mem hu (p_mul_mem_cohenApprox B (n + 1) hy'), -z, ?_⟩
    have hx_eq : x = u - (p : WittVector p k) * y := by
      rw [← hxy]; abel
    calc
      (u - (p : WittVector p k) * y') - x
        = (u - (p : WittVector p k) * y') - (u - (p : WittVector p k) * y) := by rw [hx_eq]
      _ = -((p : WittVector p k) * (y' - y)) := by ring
      _ = -((p : WittVector p k) * ((p : WittVector p k) ^ n * z)) := by rw [hzy]
      _ = (p : WittVector p k) ^ (n + 1) * (-z) := by rw [pow_succ']; ring

lemma exists_eq_pow_p_mul_iff (n : ℕ) (w : WittVector p k) :
    (∃ z : WittVector p k, w = (p : WittVector p k) ^ n * z) ↔
      (∀ r < n, w.coeff r = 0) ∧ (∀ r : ℕ, ∃ a : k, a ^ (p ^ n) = w.coeff (r + n)) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun r hr => ?_, fun r => ⟨z.coeff r, ?_⟩⟩
    · rw [mul_comm]; exact WittVector.mul_pow_charP_coeff_zero z hr
    · rw [mul_comm]; exact (WittVector.mul_pow_charP_coeff_succ z).symm
  · rintro ⟨hlt, hge⟩
    choose f hf using hge
    refine ⟨WittVector.mk p f, ?_⟩
    ext m
    by_cases hm : m < n
    · rw [hlt m hm, mul_comm, WittVector.mul_pow_charP_coeff_zero _ hm]
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + n := ⟨m - n, (Nat.sub_add_cancel (Nat.le_of_not_lt hm)).symm⟩
      rw [mul_comm, WittVector.mul_pow_charP_coeff_succ, WittVector.coeff_mk, hf r]

lemma exists_limit_of_cauchy (x : ℕ → WittVector p k)
    (hcauchy : ∀ n, ∃ z : WittVector p k, x (n + 1) - x n = (p : WittVector p k) ^ n * z) :
    let L : WittVector p k := WittVector.mk p fun r => (x (r + 1)).coeff r
    ∀ n, ∃ z : WittVector p k, L - x n = (p : WittVector p k) ^ n * z := by
  intro L
  have hdiff : ∀ n d, ∃ z : WittVector p k, x (n + d) - x n = (p : WittVector p k) ^ n * z := by
    intro n d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      rcases ih with ⟨z₁, hz₁⟩
      rcases hcauchy (n + d) with ⟨z₂, hz₂⟩
      refine ⟨z₁ + (p : WittVector p k) ^ d * z₂, ?_⟩
      calc
        x (n + (d + 1)) - x n = (x (n + d + 1) - x (n + d)) + (x (n + d) - x n) := by
          rw [← Nat.add_assoc]; abel
        _ = (p : WittVector p k) ^ (n + d) * z₂ + (p : WittVector p k) ^ n * z₁ := by rw [hz₂, hz₁]
        _ = (p : WittVector p k) ^ n * (z₁ + (p : WittVector p k) ^ d * z₂) := by
            rw [pow_add]; ring
  have hstab : ∀ r m, r + 1 ≤ m → (x m).coeff r = L.coeff r := by
    intro r m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨z, hz⟩ := hdiff (r + 1) d
    have hlt : ∀ i < r + 1, (x (r + 1 + d) - x (r + 1)).coeff i = 0 := by
      intro i hi
      rw [hz, mul_comm]
      exact WittVector.mul_pow_charP_coeff_zero z hi
    have heq := (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr hlt) r (Nat.lt_succ_self r)
    simpa [L, WittVector.coeff_mk] using heq
  intro n
  rw [exists_eq_pow_p_mul_iff]
  constructor
  · intro r hr
    have hagree : ∀ i < n, L.coeff i = (x n).coeff i :=
      fun i hi => (hstab i n (Nat.succ_le_of_lt hi)).symm
    exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hagree) r hr
  · intro r
    let M := r + n + 1
    have htrunc : L.truncate M = (x M).truncate M := by
      ext ⟨i, hi⟩
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact (hstab i M (Nat.succ_le_of_lt hi)).symm
    have hsub_trunc : (L - x n).truncate M = (x M - x n).truncate M := by
      rw [map_sub, map_sub, htrunc]
    have hcoeff_eq : (L - x n).coeff (r + n) = (x M - x n).coeff (r + n) := by
      have hlt : r + n < M := Nat.lt_succ_self (r + n)
      rw [← WittVector.coeff_truncate (L - x n) ⟨r + n, hlt⟩,
        ← WittVector.coeff_truncate (x M - x n) ⟨r + n, hlt⟩, hsub_trunc]
    obtain ⟨z, hz⟩ := hdiff n (r + 1)
    have hMeq : n + (r + 1) = M := by omega
    rw [hMeq] at hz
    refine ⟨z.coeff r, ?_⟩
    rw [hcoeff_eq, hz, mul_comm, WittVector.mul_pow_charP_coeff_succ]

lemma mem_cohenSubring_div_p {B : Set k} (hB : IsPBasis p B) {x : WittVector p k}
    (hx : x ∈ CohenSubring p k B) (hx0 : x.coeff 0 = 0) :
    ∃ y ∈ CohenSubring p k B, x = (p : WittVector p k) * y := by
  have hx1 : x ∈ cohenApprox p k B 1 := Subring.mem_iInf.mp hx 1
  obtain ⟨y, _, hy⟩ := exists_p_mul_of_mem_cohenApprox_coeff_zero hB 0 hx1 hx0
  refine ⟨y, Subring.mem_iInf.mpr fun n => ?_, hy⟩
  have hxn : x ∈ cohenApprox p k B (n + 1) := Subring.mem_iInf.mp hx (n + 1)
  obtain ⟨y', hy', hy'eq⟩ := exists_p_mul_of_mem_cohenApprox_coeff_zero hB n hxn hx0
  have heq : y = y' := mul_left_cancel₀ (WittVector.p_nonzero p k) (hy.symm.trans hy'eq)
  exact heq ▸ hy'

lemma mem_cohenSubring_div_pow_p {B : Set k} (hB : IsPBasis p B) :
    ∀ (n : ℕ) {x z : WittVector p k},
      x ∈ CohenSubring p k B → x = (p : WittVector p k) ^ n * z → z ∈ CohenSubring p k B := by
  intro n
  induction n with
  | zero =>
    intro x z hx hxz
    rw [pow_zero, one_mul] at hxz
    exact hxz ▸ hx
  | succ n ih =>
    intro x z hx hxz
    have hx0 : x.coeff 0 = 0 := by
      rw [hxz, mul_comm]
      exact WittVector.mul_pow_charP_coeff_zero z (Nat.succ_pos n)
    obtain ⟨y, hy, hxy⟩ := mem_cohenSubring_div_p hB hx hx0
    have hyz : y = (p : WittVector p k) ^ n * z := by
      apply mul_left_cancel₀ (WittVector.p_nonzero p k)
      rw [← hxy, hxz, pow_succ', mul_assoc]
    exact ih hy hyz

lemma constantCoeff_surj_cohenSubring {B : Set k} (hB : IsPBasis p B) :
    Function.Surjective
      ((WittVector.constantCoeff (p := p) (R := k)).comp (CohenSubring p k B).subtype) := by
  classical
  intro a
  obtain ⟨x₁, hx₁, hx₁0⟩ := constantCoeff_surj_cohenApprox hB 1 a
  let step : ∀ n : ℕ, { w : WittVector p k // w ∈ cohenApprox p k B (n + 1) } →
      { w : WittVector p k // w ∈ cohenApprox p k B (n + 2) } := fun n w =>
    ⟨Classical.choose (cohenApprox_lift_step hB (n + 1) w.1 w.2),
      (Classical.choose_spec (cohenApprox_lift_step hB (n + 1) w.1 w.2)).1⟩
  let g : (n : ℕ) → { w : WittVector p k // w ∈ cohenApprox p k B (n + 1) } :=
    Nat.rec ⟨x₁, hx₁⟩ step
  let seq : ℕ → WittVector p k
    | 0 => (g 0).1
    | n + 1 => (g n).1
  have hseq_mem : ∀ n, seq n ∈ cohenApprox p k B n := by
    intro n
    cases n with
    | zero => rw [cohenApprox_zero]; trivial
    | succ n => exact (g n).2
  have hcauchy : ∀ n, ∃ z : WittVector p k, seq (n + 1) - seq n = (p : WittVector p k) ^ n * z := by
    intro n
    cases n with
    | zero => exact ⟨0, by simp [seq]⟩
    | succ n =>
      exact (Classical.choose_spec (cohenApprox_lift_step hB (n + 1) (g n).1 (g n).2)).2
  let L : WittVector p k := WittVector.mk p fun r => (seq (r + 1)).coeff r
  have hL_lim := exists_limit_of_cauchy seq hcauchy
  have hL_mem : L ∈ CohenSubring p k B := by
    rw [CohenSubring, Subring.mem_iInf]
    intro n
    obtain ⟨z, hz⟩ := hL_lim n
    have hEq : L = seq n + (p : WittVector p k) ^ n * z := eq_add_of_sub_eq' hz
    rw [hEq]
    exact add_mem (hseq_mem n) (pow_p_mul_mem_cohenApprox B n z)
  refine ⟨⟨L, hL_mem⟩, ?_⟩
  change L.coeff 0 = a
  have hL0 : L.coeff 0 = x₁.coeff 0 := rfl
  rw [hL0]
  exact hx₁0

lemma ker_constantCoeff_cohenSubring {B : Set k} (hB : IsPBasis p B) :
    RingHom.ker
      ((WittVector.constantCoeff (p := p) (R := k)).comp (CohenSubring p k B).subtype) =
      Ideal.span {(p : CohenSubring p k B)} := by
  ext ⟨x, hx⟩
  simp only [RingHom.mem_ker, RingHom.comp_apply, Subring.coe_subtype,
    WittVector.constantCoeff_apply, Ideal.mem_span_singleton, dvd_def]
  constructor
  · intro hx0
    obtain ⟨y, hy, hxy⟩ := mem_cohenSubring_div_p hB hx hx0
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    simpa using hxy
  · rintro ⟨⟨y, hy⟩, hxy⟩
    have h1 : x = (p : WittVector p k) * y := by
      have := congrArg Subtype.val hxy
      simpa using this
    rw [h1, mul_comm]
    exact WittVector.mul_charP_coeff_zero y

lemma isAdicComplete_cohenSubring {B : Set k} (hB : IsPBasis p B) :
    IsAdicComplete (Ideal.span {(p : CohenSubring p k B)}) (CohenSubring p k B) where
  haus' := by
    intro ⟨x, hx⟩ h
    apply Subtype.ext
    ext r
    have hr := h (r + 1)
    simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.zero,
      Ideal.mem_span_singleton, dvd_def] at hr
    rcases hr with ⟨⟨y, hy⟩, hxy⟩
    have h1 : x = (p : WittVector p k) ^ (r + 1) * y := by
      have := congrArg Subtype.val hxy
      simpa using this
    simp only [ZeroMemClass.coe_zero, WittVector.zero_coeff]
    rw [h1, mul_comm]
    exact WittVector.mul_pow_charP_coeff_zero y (Nat.lt_succ_self r)
  prec' := by
    intro f hf
    have hcauchy : ∀ n, ∃ z : WittVector p k,
        (f (n + 1)).1 - (f n).1 = (p : WittVector p k) ^ n * z := by
      intro n
      have hmn := hf (Nat.le_succ n)
      simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
        Ideal.mem_span_singleton, dvd_def] at hmn
      rcases hmn with ⟨⟨y, hy⟩, hxy⟩
      refine ⟨-y, ?_⟩
      have h1 : (f n).1 - (f (n + 1)).1 = (p : WittVector p k) ^ n * y := by
        have := congrArg Subtype.val hxy
        simpa using this
      calc
        (f (n + 1)).1 - (f n).1 = -((f n).1 - (f (n + 1)).1) := by ring
        _ = -((p : WittVector p k) ^ n * y) := by rw [h1]
        _ = (p : WittVector p k) ^ n * (-y) := by ring
    let L : WittVector p k := WittVector.mk p fun r => (f (r + 1)).1.coeff r
    have hL_lim := exists_limit_of_cauchy (fun n => (f n).1) hcauchy
    have hL_mem : L ∈ CohenSubring p k B := by
      rw [CohenSubring, Subring.mem_iInf]
      intro n
      obtain ⟨z, hz⟩ := hL_lim n
      have hEq : L = (f n).1 + (p : WittVector p k) ^ n * z := eq_add_of_sub_eq' hz
      rw [hEq]
      exact add_mem (Subring.mem_iInf.mp (f n).2 n) (pow_p_mul_mem_cohenApprox B n z)
    refine ⟨⟨L, hL_mem⟩, fun n => ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton, dvd_def]
    obtain ⟨z, hz⟩ := hL_lim n
    have hz_mem : z ∈ CohenSubring p k B :=
      mem_cohenSubring_div_pow_p hB n (sub_mem hL_mem (f n).2) hz
    refine ⟨⟨-z, neg_mem hz_mem⟩, Subtype.ext ?_⟩
    have : (f n).1 - L = (p : WittVector p k) ^ n * (-z) := by
      calc
        (f n).1 - L = -(L - (f n).1) := by ring
        _ = -((p : WittVector p k) ^ n * z) := by rw [hz]
        _ = (p : WittVector p k) ^ n * (-z) := by ring
    simpa using this

lemma isUnit_of_coeff_zero_ne_zero_cohenSubring {B : Set k} (hB : IsPBasis p B)
    (x : CohenSubring p k B) (hx0 : x.1.coeff 0 ≠ 0) : IsUnit x := by
  let C := CohenSubring p k B
  let I : Ideal C := Ideal.span {(p : C)}
  have : IsAdicComplete I C := isAdicComplete_cohenSubring hB
  obtain ⟨y₀, hy₀⟩ := constantCoeff_surj_cohenSubring hB (x.1.coeff 0)⁻¹
  have h1sub0 : (1 - x * y₀).1.coeff 0 = 0 := by
    change (WittVector.constantCoeff (p := p) (R := k)) (1 - x.1 * y₀.1) = 0
    rw [map_sub, map_one, map_mul, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply]
    have hy₀' : y₀.1.coeff 0 = (x.1.coeff 0)⁻¹ := hy₀
    rw [hy₀', mul_inv_cancel₀ hx0, sub_self]
  obtain ⟨r_val, hr_mem, h1sub⟩ := mem_cohenSubring_div_p hB (1 - x * y₀).2 h1sub0
  let r : C := ⟨r_val, hr_mem⟩
  have hxy₀ : x * y₀ = 1 - (p : C) * r := by
    have hEq : (1 : C) - x * y₀ = (p : C) * r := Subtype.ext (by simpa [r] using h1sub)
    calc
      x * y₀ = 1 - (1 - x * y₀) := by ring
      _ = 1 - (p : C) * r := by rw [hEq]
  let s : ℕ → C := fun n => y₀ * ∑ i ∈ Finset.range n, ((p : C) * r) ^ i
  have hs_cauchy : ∀ {m n}, m ≤ n → s m ≡ s n [SMOD (I ^ m • ⊤ : Submodule C C)] := by
    intro m n hmn
    simp only [smul_eq_mul, Ideal.mul_top, I, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton]
    have hdiff : s m - s n = -(y₀ * ∑ i ∈ Finset.Ico m n, ((p : C) * r) ^ i) := by
      dsimp only [s]
      have hsplit := Finset.sum_range_add_sum_Ico (fun i => ((p : C) * r) ^ i) hmn
      rw [← hsplit, mul_add]
      ring
    rw [hdiff]
    refine dvd_neg.mpr (dvd_mul_of_dvd_right ?_ _)
    refine Finset.dvd_sum fun i hi => ?_
    have him : m ≤ i := (Finset.mem_Ico.mp hi).1
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : C) him) _
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) s hs_cauchy
  have hxL : x * L = 1 := by
    rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro n
    have h1 : x * s n ≡ x * L [SMOD (I ^ n • ⊤ : Submodule C C)] := by
      have hn := hL n
      simp only [smul_eq_mul, Ideal.mul_top, I, Ideal.span_singleton_pow, SModEq.sub_mem,
        Ideal.mem_span_singleton] at hn ⊢
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hn x
    have h2 : x * s n ≡ 1 [SMOD (I ^ n • ⊤ : Submodule C C)] := by
      simp only [smul_eq_mul, Ideal.mul_top, I, Ideal.span_singleton_pow, SModEq.sub_mem,
        Ideal.mem_span_singleton]
      have hgeom : x * s n - 1 = -((p : C) ^ n * r ^ n) := by
        dsimp only [s]
        rw [← mul_assoc, hxy₀, ← mul_pow]
        have hgs : ∀ m : ℕ, (1 - (p : C) * r) * ∑ i ∈ Finset.range m, ((p : C) * r) ^ i =
            1 - ((p : C) * r) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
            ring
        rw [hgs n]
        ring
      rw [hgeom]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact h1.symm.trans h2
  exact isUnit_iff_exists_inv.mpr ⟨L, hxL⟩

lemma irreducible_p_cohenSubring {B : Set k} (hB : IsPBasis p B) :
    Irreducible (p : CohenSubring p k B) := by
  have hp_ne : (p : CohenSubring p k B) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    exact WittVector.p_nonzero p k (by simpa using this)
  have hnotunit : ¬ IsUnit (p : CohenSubring p k B) := by
    intro hu
    have h1 := ((WittVector.constantCoeff (p := p) (R := k)).comp
      (CohenSubring p k B).subtype).isUnit_map hu
    have h2 : ((WittVector.constantCoeff (p := p) (R := k)).comp
        (CohenSubring p k B).subtype) (p : CohenSubring p k B) = 0 := by
      change (p : WittVector p k).coeff 0 = 0
      exact WittVector.coeff_p_zero p k
    rw [h2] at h1
    exact not_isUnit_zero h1
  refine ⟨hnotunit, fun a b hab => ?_⟩
  have hab0 : a.1.coeff 0 * b.1.coeff 0 = 0 := by
    have h1 := congrArg (fun w : CohenSubring p k B => w.1.coeff 0) hab
    have h2 : (a * b).1.coeff 0 = a.1.coeff 0 * b.1.coeff 0 := WittVector.mul_coeff_zero a.1 b.1
    have h3 : (p : CohenSubring p k B).1.coeff 0 = 0 := WittVector.coeff_p_zero p k
    rw [h3, h2] at h1
    exact h1.symm
  rcases mul_eq_zero.mp hab0 with ha0 | hb0
  · obtain ⟨a', ha'mem, ha'eq⟩ := mem_cohenSubring_div_p hB a.2 ha0
    have ha_eq : a = (p : CohenSubring p k B) * ⟨a', ha'mem⟩ := Subtype.ext (by simpa using ha'eq)
    rw [ha_eq, mul_assoc] at hab
    have h1 : (⟨a', ha'mem⟩ : CohenSubring p k B) * b = 1 :=
      mul_left_cancel₀ hp_ne (by rw [← hab, mul_one])
    exact Or.inr (isUnit_iff_exists_inv'.mpr ⟨⟨a', ha'mem⟩, h1⟩)
  · obtain ⟨b', hb'mem, hb'eq⟩ := mem_cohenSubring_div_p hB b.2 hb0
    have hb_eq : b = (p : CohenSubring p k B) * ⟨b', hb'mem⟩ := Subtype.ext (by simpa using hb'eq)
    rw [hb_eq, mul_left_comm] at hab
    have h1 : a * (⟨b', hb'mem⟩ : CohenSubring p k B) = 1 :=
      mul_left_cancel₀ hp_ne (by rw [← hab, mul_one])
    exact Or.inl (isUnit_iff_exists_inv.mpr ⟨⟨b', hb'mem⟩, h1⟩)

lemma exists_unit_mul_pow_p_cohenSubring {B : Set k} (hB : IsPBasis p B)
    (x : CohenSubring p k B) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : (CohenSubring p k B)ˣ), x = u * (p : CohenSubring p k B) ^ n := by
  have hex : ∃ r : ℕ, x.1.coeff r ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    apply Subtype.ext
    ext r
    simpa using h r
  rcases hex with ⟨r, hr⟩
  induction r generalizing x with
  | zero =>
    obtain ⟨u, hu⟩ := isUnit_of_coeff_zero_ne_zero_cohenSubring hB x hr
    exact ⟨0, u, by rw [pow_zero, mul_one, hu]⟩
  | succ r ih =>
    by_cases hx0 : x.1.coeff 0 = 0
    · obtain ⟨y_val, hy_mem, hxy⟩ := mem_cohenSubring_div_p hB x.2 hx0
      let y : CohenSubring p k B := ⟨y_val, hy_mem⟩
      have hyr : y.1.coeff r ≠ 0 := by
        intro h0
        apply hr
        rw [hxy, mul_comm, WittVector.mul_charP_coeff_succ]
        change (y.1.coeff r) ^ p = 0
        rw [h0, zero_pow hp.out.ne_zero]
      have hy_ne : y ≠ 0 := by
        intro h0; apply hyr; simp [h0]
      obtain ⟨n, u, hu⟩ := ih y hy_ne hyr
      refine ⟨n + 1, u, ?_⟩
      have hx_eq : x = (p : CohenSubring p k B) * y := Subtype.ext (by simpa [y] using hxy)
      rw [hx_eq, hu, pow_succ]
      ring
    · obtain ⟨u, hu⟩ := isUnit_of_coeff_zero_ne_zero_cohenSubring hB x hx0
      exact ⟨0, u, by rw [pow_zero, mul_one, hu]⟩

lemma cohenSubring_properties {B : Set k} (hB : IsPBasis p B) :
    ∃ hDVR : IsDiscreteValuationRing (CohenSubring p k B),
      @IsLocalRing.maximalIdeal (CohenSubring p k B) _ hDVR.toIsLocalRing =
        Ideal.span {(p : CohenSubring p k B)} ∧
      IsAdicComplete (Ideal.span {(p : CohenSubring p k B)}) (CohenSubring p k B) ∧
      Function.Surjective
        ((WittVector.constantCoeff (p := p) (R := k)).comp (CohenSubring p k B).subtype) ∧
      RingHom.ker
        ((WittVector.constantCoeff (p := p) (R := k)).comp (CohenSubring p k B).subtype) =
        Ideal.span {(p : CohenSubring p k B)} ∧
      Nonempty ((CohenSubring p k B ⧸ Ideal.span {(p : CohenSubring p k B)}) ≃+* k) := by
  have hDVR : IsDiscreteValuationRing (CohenSubring p k B) :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨(p : CohenSubring p k B), irreducible_p_cohenSubring hB,
        fun {x} hx => by
          obtain ⟨n, u, hu⟩ := exists_unit_mul_pow_p_cohenSubring hB x hx
          exact ⟨n, u, by rw [hu, mul_comm]⟩⟩
  have hsurj := constantCoeff_surj_cohenSubring hB
  have hker := ker_constantCoeff_cohenSubring hB
  have hequiv : (CohenSubring p k B ⧸ Ideal.span {(p : CohenSubring p k B)}) ≃+* k :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hmax_ideal : (Ideal.span {(p : CohenSubring p k B)}).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact hequiv.toMulEquiv.isField (Field.toIsField k)
  have hmax_eq : @IsLocalRing.maximalIdeal (CohenSubring p k B) _ hDVR.toIsLocalRing =
      Ideal.span {(p : CohenSubring p k B)} :=
    (@IsLocalRing.eq_maximalIdeal (CohenSubring p k B) _ hDVR.toIsLocalRing _ hmax_ideal).symm
  exact ⟨hDVR, hmax_eq, isAdicComplete_cohenSubring hB, hsurj, hker, ⟨hequiv⟩⟩

end CohenConstruction

section PerfectComparison

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]

lemma witt_span_p_eq_ker_iff :
    (Ideal.span {(p : WittVector p k)} =
      RingHom.ker (WittVector.constantCoeff (p := p) (R := k))) ↔
    (∀ y : k, ∃ x : k, x ^ p = y) := by
  constructor
  · intro h y
    let w : WittVector p k := WittVector.mk p fun n => if n = 1 then y else 0
    have hw_ker : w ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := k)) := by
      change w.coeff 0 = 0
      simp [w, WittVector.coeff_mk]
    rw [← h, Ideal.mem_span_singleton, dvd_def] at hw_ker
    rcases hw_ker with ⟨u, hu⟩
    refine ⟨u.coeff 0, ?_⟩
    have h1 := congrArg (fun z : WittVector p k => z.coeff 1) hu
    rw [mul_comm, WittVector.mul_charP_coeff_succ] at h1
    simpa [w, WittVector.coeff_mk] using h1.symm
  · intro hperf
    ext w
    simp only [Ideal.mem_span_singleton, dvd_def, RingHom.mem_ker, WittVector.constantCoeff_apply]
    constructor
    · rintro ⟨u, rfl⟩
      rw [mul_comm]
      exact WittVector.mul_charP_coeff_zero u
    · intro hw0
      choose f hf using fun m => hperf (w.coeff (m + 1))
      refine ⟨WittVector.mk p f, ?_⟩
      ext m
      cases m with
      | zero => rw [hw0, mul_comm, WittVector.mul_charP_coeff_zero]
      | succ m => rw [mul_comm, WittVector.mul_charP_coeff_succ, WittVector.coeff_mk, hf m]

lemma perfect_empty_pBasis (hperf : ∀ y : k, ∃ x : k, x ^ p = y) :
    IsPBasis p (∅ : Set k) ∧ CohenSubring p k ∅ = ⊤ := by
  classical
  let e0 : PExp p (∅ : Set k) := ⟨0, fun b => b.2.elim⟩
  have hsub : ∀ e : PExp p (∅ : Set k), e = e0 := by
    intro e; apply Subtype.ext; ext b; exact b.2.elim
  have heval : ∀ c : PExp p (∅ : Set k) →₀ k, pEval p (∅ : Set k) c = (c e0) ^ p := by
    intro c
    rw [pEval, Finsupp.sum]
    by_cases hmem : e0 ∈ c.support
    · rw [Finset.sum_eq_single e0]
      · simp [e0, monVal_zero]
      · intro e _ hne; exact absurd (hsub e) hne
      · intro h; exact absurd hmem h
    · have h0 : c e0 = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, zero_pow hp.out.ne_zero]
      refine Finset.sum_eq_zero fun e he => absurd (hsub e ▸ he) hmem
  constructor
  · constructor
    · intro c₁ c₂ h
      change pEval p (∅ : Set k) c₁ = pEval p (∅ : Set k) c₂ at h
      rw [heval, heval] at h
      have hdiff : (c₁ e0 - c₂ e0) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
      have heq : c₁ e0 = c₂ e0 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)
      ext e; rw [hsub e]; exact heq
    · intro y
      obtain ⟨x, hx⟩ := hperf y
      refine ⟨Finsupp.single e0 x, ?_⟩
      change pEval p (∅ : Set k) (Finsupp.single e0 x) = y
      rw [heval, Finsupp.single_eq_same, hx]
  · have hperf_pow : ∀ n (y : k), ∃ x : k, x ^ (p ^ n) = y := by
      intro n
      induction n with
      | zero => intro y; exact ⟨y, by simp⟩
      | succ n ih =>
        intro y
        obtain ⟨z, hz⟩ := hperf y
        obtain ⟨x, hx⟩ := ih z
        exact ⟨x, by rw [pow_succ, pow_mul, hx, hz]⟩
    rw [eq_top_iff]
    intro w _
    rw [CohenSubring, Subring.mem_iInf]
    intro n
    apply Subring.subset_closure
    left
    choose f hf using fun m => hperf_pow n (w.coeff m)
    refine ⟨WittVector.mk p f, ?_⟩
    ext m
    rw [WittVector.map_coeff, iterateFrobenius_def, WittVector.coeff_mk, hf m]

end PerfectComparison

end OMA.P_mo_449226_c2

open OMA.P_mo_449226_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_449226_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ k _ _
    exact exists_isPBasis
  · intro p _ k _ _ B hB
    exact cohenSubring_properties hB
  · intro p _ k _ _
    exact ⟨witt_span_p_eq_ker_iff, perfect_empty_pBasis⟩
