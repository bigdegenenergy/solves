import OMAStatements.S_mo_388726_c3

/-!
Proof of `OMA.S_mo_388726_c3.main`.

The single-witness equivalence in Part 1 and the primitive recursive halting reduction in Part 5
are adapted from `mo-388726-c2`. The remaining parts establish:
- the equivalent finite-prefix test-bound characterization for uniform computable families;
- uniform `Partrec` equality deciders on `Nat.Partrec.Code` for eventually linear-recurrent
  (C-finite) functions over `ℚ`, polynomials in `Polynomial ℕ` of unknown degree, and
  `k`-automatic functions (`k ≥ 2`);
- undecidability of zero-equality for monotone `{0, 1}`-valued eventually constant `Primrec₂`
  families, for integer-coefficient polynomial `Primrec₂` families of unknown degree, and for
  primitive recursive program codes (`IsPrimCode`).
-/

namespace OMA.P_mo_388726_c3

open OMA.S_mo_388726_c3
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ### Part 1: General uniform characterization -/

lemma part1_single (ι : Type) [Primcodable ι] (F G : ι → ℕ → ℕ)
    (hf : Computable₂ F) (hg : Computable₂ G) :
    ComputablePred (fun i => F i = G i) ↔
      ∃ t : ι → ℕ, Computable t ∧ ∀ i, F i (t i) = G i (t i) → F i = G i := by
  classical
  constructor
  · intro h
    let P := fun i n => F i = G i ∨ F i n ≠ G i n
    have hp : ComputablePred (fun x : ι × ℕ => P x.1 x.2) := by
      apply Computable.computablePred
      have he : Computable (fun x : ι × ℕ => decide (F x.1 x.2 = G x.1 x.2)) :=
        Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst Computable.snd)
          (hg.comp Computable.fst Computable.snd)
      exact (Primrec.or.to_comp.comp (h.decide.comp Computable.fst)
        (Primrec.not.to_comp.comp he)).of_eq (by intro x; simp [P])
    have ex : ∀ i, ∃ n, P i n := by
      intro i
      by_cases e : F i = G i
      · exact ⟨0, Or.inl e⟩
      · obtain ⟨n, hn⟩ := Function.ne_iff.mp e
        exact ⟨n, Or.inr hn⟩
    refine ⟨_, Computable.find (P := P) hp ex, fun i hi => ?_⟩
    exact (Nat.find_spec (ex i)).resolve_right (fun hn => hn hi)
  · rintro ⟨t, ht, test⟩
    have hc : Computable (fun i => decide (F i (t i) = G i (t i))) :=
      Primrec.eq.decide.to_comp.comp (hf.comp Computable.id ht) (hg.comp Computable.id ht)
    exact hc.computablePred.of_eq fun i => ⟨test i, fun e => congrFun e _⟩

lemma part1_prefix (ι : Type) [Primcodable ι] (F G : ι → ℕ → ℕ)
    (hf : Computable₂ F) (hg : Computable₂ G) :
    ComputablePred (fun i => F i = G i) ↔
      ∃ B : ι → ℕ, Computable B ∧ ∀ i, (∀ n < B i, F i n = G i n) → F i = G i := by
  constructor
  · intro h
    obtain ⟨t, ht, test⟩ := (part1_single ι F G hf hg).mp h
    refine ⟨fun i => t i + 1, Primrec.succ.to_comp.comp ht, fun i hi => ?_⟩
    exact test i (hi (t i) (Nat.lt_succ_self _))
  · rintro ⟨B, hB, hbound⟩
    let step : ι → ℕ × Bool → Bool := fun i p => p.2 && decide (F i p.1 = G i p.1)
    have hstep : Computable₂ step := by
      have heq : Computable (fun x : ι × (ℕ × Bool) => decide (F x.1 x.2.1 = G x.1 x.2.1)) :=
        Primrec.eq.decide.to_comp.comp
          (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
          (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      exact Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) heq
    have hc := Computable.nat_rec hB (Computable.const true) hstep
    have hspec : ∀ (i : ι) (m : ℕ),
        Nat.rec (motive := fun _ => Bool) true (fun y IH => step i (y, IH)) m = true ↔
          ∀ n < m, F i n = G i n := by
      intro i m
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [step, Bool.and_eq_true, decide_eq_true_eq, ih]
        constructor
        · rintro ⟨h1, h2⟩ n hn
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact h1 n hlt
          · exact h2
        · intro h
          exact ⟨fun n hn => h n (Nat.lt_succ_of_lt hn), h m (Nat.lt_succ_self m)⟩
    classical
    have hc_dec : Computable (fun i => decide (F i = G i)) := by
      refine hc.of_eq fun i => ?_
      cases hval : Nat.rec (motive := fun _ => Bool) true (fun y IH => step i (y, IH)) (B i) with
      | true =>
        symm
        exact decide_eq_true (hbound i ((hspec i (B i)).mp hval))
      | false =>
        symm
        refine decide_eq_false fun he => ?_
        have ht := (hspec i (B i)).mpr (fun n _ => congrFun he n)
        rw [hval] at ht
        exact Bool.false_ne_true ht
    exact hc_dec.computablePred

/-! ### Generic bounded-prefix decider on `Nat.Partrec.Code` -/

lemma decidesOn_of_prefixBound {P : Type} [Primcodable P]
    {R : P → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (B : P → ℕ) (hB : Computable B)
    (hbound : ∀ p f g, R p f g → (∀ n < B p, f n = g n) → f = g) :
    DecidesOn R := by
  let step : (Code × Code × P) → ℕ × Bool →. Bool :=
    fun x p => (x.1.eval p.1).bind fun v₁ =>
      (x.2.1.eval p.1).map fun v₂ => p.2 && decide (v₁ = v₂)
  have hstep : Partrec₂ step := by
    have he1 : Partrec (fun z : (Code × Code × P) × (ℕ × Bool) => z.1.1.eval z.2.1) :=
      eval_part.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have he2 : Partrec (fun w : ((Code × Code × P) × (ℕ × Bool)) × ℕ => w.1.1.2.1.eval w.1.2.1) :=
      eval_part.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have hfin : Computable (fun u : (((Code × Code × P) × (ℕ × Bool)) × ℕ) × ℕ =>
        u.1.1.2.2 && decide (u.1.2 = u.2)) :=
      Primrec.and.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    exact he1.bind (he2.map hfin)
  let dec : Code × Code × P →. Bool :=
    fun x => Nat.rec (Part.some true) (fun y IH => IH.bind fun b => step x (y, b)) (B x.2.2)
  have hdec : Partrec dec :=
    Partrec.nat_rec (hB.comp (Computable.snd.comp Computable.snd))
      (Computable.const true).partrec hstep
  refine ⟨dec, hdec, fun c₁ c₂ p f g hc₁ hc₂ hr => ?_⟩
  have hrec : ∀ m : ℕ, ∃ b : Bool,
      Nat.rec (Part.some true) (fun y IH => IH.bind fun b => step (c₁, c₂, p) (y, b)) m =
        Part.some b ∧ (b = true ↔ ∀ n < m, f n = g n) := by
    intro m
    induction m with
    | zero => exact ⟨true, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨b, hb, hiff⟩ := ih
      refine ⟨b && decide (f m = g m), ?_, ?_⟩
      · simp only [hb, Part.bind_some, step, hc₁ m, hc₂ m, Part.map_some]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hiff]
        constructor
        · rintro ⟨h1, h2⟩ n hn
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact h1 n hlt
          · exact h2
        · intro h
          exact ⟨fun n hn => h n (Nat.lt_succ_of_lt hn), h m (Nat.lt_succ_self m)⟩
  obtain ⟨b, hb, hiff⟩ := hrec (B p)
  exact ⟨b, hb, hiff.trans ⟨hbound p f g hr, fun he n _ => congrFun he n⟩⟩

/-! ### Part 2: Eventually linear-recurrent (C-finite) functions over `ℚ` -/

def shiftMap : Module.End ℚ (ℕ → ℚ) where
  toFun u n := u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shiftMap_pow_apply (k : ℕ) (u : ℕ → ℚ) (n : ℕ) :
    (shiftMap ^ k) u n = u (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (shiftMap ^ k) u (n + 1) = u (n + (k + 1))
    rw [ih (n + 1)]
    congr 1
    omega

lemma aeval_shiftMap_apply (P : Polynomial ℚ) (u : ℕ → ℚ) (n : ℕ) :
    Polynomial.aeval shiftMap P u n =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u (n + k) := by
  conv_lhs => rw [P.as_sum_range]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shiftMap_pow_apply]

lemma aeval_shiftMap_zero_tail (Q : Polynomial ℚ) (u : ℕ → ℚ) (N : ℕ)
    (hu : ∀ n, N ≤ n → u n = 0) :
    ∀ n, N ≤ n → Polynomial.aeval shiftMap Q u n = 0 := by
  intro n hn
  rw [aeval_shiftMap_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hu (n + k) (by omega), mul_zero]

lemma exists_monic_annihilator (N d : ℕ) (f : ℕ → ℕ)
    (hf : IsEventuallyLinearRecurrent N d f) :
    ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = d ∧
      ∀ n, N ≤ n → Polynomial.aeval shiftMap P (fun m => (f m : ℚ)) n = 0 := by
  obtain ⟨coeff, hcoeff⟩ := hf
  let S : Polynomial ℚ := ∑ j : Fin d, Polynomial.C (coeff j) * Polynomial.X ^ (j : ℕ)
  have hSdeg : S.degree < (Polynomial.X ^ d : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    refine Finset.sum_induction (fun j : Fin d => Polynomial.C (coeff j) * Polynomial.X ^ (j : ℕ))
      (fun q : Polynomial ℚ => q.degree < (d : WithBot ℕ))
      (fun _ _ ha hb => lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha hb))
      (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe d)
      (fun j _ => lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
        (WithBot.coe_lt_coe.mpr j.isLt))
  let P : Polynomial ℚ := Polynomial.X ^ d - S
  have hPmonic : P.Monic := (Polynomial.monic_X_pow d).sub_of_left hSdeg
  have hPdeg : P.natDegree = d := by
    have hd : P.degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hSdeg, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  refine ⟨P, hPmonic, hPdeg, fun n hn => ?_⟩
  have h1 : Polynomial.aeval shiftMap P (fun m => (f m : ℚ)) n =
      (f (n + d) : ℚ) - ∑ j : Fin d, coeff j * (f (n + j) : ℚ) := by
    simp only [P, S, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, LinearMap.sum_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, shiftMap_pow_apply]
  rw [h1, hcoeff n hn, sub_self]

lemma eq_of_eventuallyLinearRecurrent (N₁ d₁ N₂ d₂ : ℕ) (f g : ℕ → ℕ)
    (hf : IsEventuallyLinearRecurrent N₁ d₁ f)
    (hg : IsEventuallyLinearRecurrent N₂ d₂ g)
    (hinit : ∀ n < max N₁ N₂ + d₁ + d₂, f n = g n) :
    f = g := by
  obtain ⟨P₁, hP₁m, hP₁d, hP₁a⟩ := exists_monic_annihilator N₁ d₁ f hf
  obtain ⟨P₂, hP₂m, hP₂d, hP₂a⟩ := exists_monic_annihilator N₂ d₂ g hg
  let P : Polynomial ℚ := P₁ * P₂
  have hPm : P.Monic := hP₁m.mul hP₂m
  have hPd : P.natDegree = d₁ + d₂ := by
    rw [hP₁m.natDegree_mul hP₂m, hP₁d, hP₂d]
  let uf : ℕ → ℚ := fun m => (f m : ℚ)
  let ug : ℕ → ℚ := fun m => (g m : ℚ)
  have hPa : ∀ n, max N₁ N₂ ≤ n → Polynomial.aeval shiftMap P (uf - ug) n = 0 := by
    intro n hn
    rw [map_sub, Pi.sub_apply]
    have h1 : Polynomial.aeval shiftMap P uf n = 0 := by
      have : P = P₂ * P₁ := mul_comm P₁ P₂
      rw [this, map_mul]
      exact aeval_shiftMap_zero_tail P₂ _ N₁ hP₁a n (le_trans (le_max_left N₁ N₂) hn)
    have h2 : Polynomial.aeval shiftMap P ug n = 0 := by
      rw [map_mul]
      exact aeval_shiftMap_zero_tail P₁ _ N₂ hP₂a n (le_trans (le_max_right N₁ N₂) hn)
    rw [h1, h2, sub_self]
  have hall : ∀ m : ℕ, uf m = ug m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < max N₁ N₂ + d₁ + d₂
      · exact congrArg Nat.cast (hinit m hm)
      · have hm' : max N₁ N₂ + d₁ + d₂ ≤ m := not_lt.mp hm
        set n := m - (d₁ + d₂)
        have hN : max N₁ N₂ ≤ n := by omega
        have hmn : n + (d₁ + d₂) = m := by omega
        have h0 := hPa n hN
        rw [aeval_shiftMap_apply, hPd, Finset.sum_range_succ] at h0
        have hlead : P.coeff (d₁ + d₂) = 1 := by
          rw [← hPd]; exact hPm.coeff_natDegree
        have hsum : ∑ k ∈ Finset.range (d₁ + d₂), P.coeff k * (uf - ug) (n + k) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hlt : n + k < m := by omega
          rw [Pi.sub_apply, ih (n + k) hlt, sub_self, mul_zero]
        rw [hsum, zero_add, hlead, one_mul, hmn, Pi.sub_apply] at h0
        exact sub_eq_zero.mp h0
  funext m
  exact Nat.cast_injective (hall m)

lemma part2_linearRecurrent :
    DecidesOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) => fun f g =>
      IsEventuallyLinearRecurrent p.1.1 p.1.2 f ∧
      IsEventuallyLinearRecurrent p.2.1 p.2.2 g) := by
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => max p.1.1 p.2.1 + p.1.2 + p.2.2
  have hB : Computable B := by
    have hmax : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 + (p.2.1 - p.1.1)) :=
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    have hsum : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (p.1.1 + (p.2.1 - p.1.1)) + p.1.2 + p.2.2) :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp hmax (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)
    refine hsum.to_comp.of_eq fun p => ?_
    simp only [B]
    omega
  exact decidesOn_of_prefixBound B hB fun p f g ⟨hf, hg⟩ hinit =>
    eq_of_eventuallyLinearRecurrent p.1.1 p.1.2 p.2.1 p.2.2 f g hf hg hinit

/-! ### Part 3: Polynomials with natural-number coefficients (unknown degree) -/

lemma coeff_le_eval_one (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  by_cases hi : i ∈ p.support
  · calc p.coeff i = p.coeff i * 1 ^ i := by simp
      _ ≤ ∑ j ∈ p.support, p.coeff j * 1 ^ j :=
        Finset.single_le_sum (f := fun j => p.coeff j * 1 ^ j) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact Nat.zero_le _

lemma natPoly_eq_of_eval_base (B : ℕ) (hB : 2 ≤ B) :
    ∀ (n : ℕ) (p q : Polynomial ℕ),
      p.natDegree + q.natDegree ≤ n →
      (∀ i, p.coeff i < B) → (∀ i, q.coeff i < B) →
      p.eval B = q.eval B → p = q := by
  intro n
  induction n with
  | zero =>
    intro p q hdeg _ _ hev
    have hp0 : p.natDegree = 0 := by omega
    have hq0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.eq_C_of_natDegree_eq_zero hq0] at hev ⊢
    simp only [Polynomial.eval_C] at hev
    rw [hev]
  | succ n ih =>
    intro p q hdeg hp hq hev
    have hp_ev : p.eval B = B * p.divX.eval B + p.coeff 0 := by
      have := congrArg (Polynomial.eval B) (Polynomial.X_mul_divX_add p)
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using
        this.symm
    have hq_ev : q.eval B = B * q.divX.eval B + q.coeff 0 := by
      have := congrArg (Polynomial.eval B) (Polynomial.X_mul_divX_add q)
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using
        this.symm
    have hc0 : p.coeff 0 = q.coeff 0 := by
      have hmod := congrArg (· % B) hev
      rw [hp_ev, hq_ev, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] at hmod
      exact hmod
    have hdiv_ev : p.divX.eval B = q.divX.eval B := by
      have hdiv := congrArg (· / B) hev
      have hBpos : 0 < B := by omega
      rw [hp_ev, hq_ev, Nat.mul_add_div hBpos, Nat.mul_add_div hBpos,
        Nat.div_eq_of_lt (hp 0), Nat.div_eq_of_lt (hq 0), add_zero, add_zero] at hdiv
      exact hdiv
    have hdiv_deg : ∀ r : Polynomial ℕ, r.divX.natDegree ≤ r.natDegree - 1 := by
      intro r
      by_cases hr : r.divX = 0
      · simp [hr]
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [Polynomial.coeff_divX]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hp_div : p.divX.natDegree ≤ p.natDegree - 1 := hdiv_deg p
    have hq_div : q.divX.natDegree ≤ q.natDegree - 1 := hdiv_deg q
    have hdeg' : p.divX.natDegree + q.divX.natDegree ≤ n := by omega
    have hdiv_eq : p.divX = q.divX :=
      ih p.divX q.divX hdeg'
        (fun i => by rw [Polynomial.coeff_divX]; exact hp (i + 1))
        (fun i => by rw [Polynomial.coeff_divX]; exact hq (i + 1))
        hdiv_ev
    rw [← Polynomial.X_mul_divX_add p, ← Polynomial.X_mul_divX_add q, hdiv_eq, hc0]

lemma natPoly_eq_of_two_evals (p q : Polynomial ℕ)
    (h1 : p.eval 1 = q.eval 1)
    (h2 : p.eval (p.eval 1 + 1) = q.eval (p.eval 1 + 1)) : p = q := by
  by_cases h0 : p.eval 1 = 0
  · ext i
    have hp : p.coeff i = 0 := Nat.eq_zero_of_le_zero (h0 ▸ coeff_le_eval_one p i)
    have hq : q.coeff i = 0 := Nat.eq_zero_of_le_zero ((h1 ▸ h0) ▸ coeff_le_eval_one q i)
    rw [hp, hq]
  · refine natPoly_eq_of_eval_base (p.eval 1 + 1) (by omega)
      (p.natDegree + q.natDegree) p q le_rfl ?_ ?_ h2
    · intro i; exact Nat.lt_succ_of_le (coeff_le_eval_one p i)
    · intro i; exact Nat.lt_succ_of_le (h1 ▸ coeff_le_eval_one q i)

lemma part3_natPolynomial :
    DecidesOn (fun (_ : Unit) f g => IsNatPolynomial f ∧ IsNatPolynomial g) := by
  let dec : Code × Code × Unit →. Bool := fun x =>
    (x.1.eval 1).bind fun a₁ =>
      (x.2.1.eval 1).bind fun a₂ =>
        (x.1.eval (a₁ + 1)).bind fun b₁ =>
          (x.2.1.eval (a₁ + 1)).map fun b₂ =>
            decide (a₁ = a₂) && decide (b₁ = b₂)
  have hdec : Partrec dec := by
    have h1 : Partrec (fun x : Code × Code × Unit => x.1.eval 1) :=
      eval_part.comp Computable.fst (Computable.const 1)
    have h2 : Partrec (fun y : (Code × Code × Unit) × ℕ => y.1.2.1.eval 1) :=
      eval_part.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) (Computable.const 1)
    have h3 : Partrec (fun z : ((Code × Code × Unit) × ℕ) × ℕ => z.1.1.1.eval (z.1.2 + 1)) :=
      eval_part.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))
    have h4 : Partrec (fun w : (((Code × Code × Unit) × ℕ) × ℕ) × ℕ =>
        w.1.1.1.2.1.eval (w.1.1.2 + 1)) :=
      eval_part.comp
        (Computable.fst.comp
          (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
        (Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
    have hfin : Computable (fun u : ((((Code × Code × Unit) × ℕ) × ℕ) × ℕ) × ℕ =>
        decide (u.1.1.1.2 = u.1.1.2) && decide (u.1.2 = u.2)) :=
      Primrec.and.to_comp.comp
        (Primrec.eq.decide.to_comp.comp
          (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    exact h1.bind (h2.bind (h3.bind (h4.map hfin)))
  refine ⟨dec, hdec, fun c₁ c₂ _ f g hc₁ hc₂ ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ => ?_⟩
  refine ⟨decide (f 1 = g 1) && decide (f (f 1 + 1) = g (f 1 + 1)), ?_, ?_⟩
  · dsimp only [dec]
    rw [hc₁ 1, Part.bind_some, hc₂ 1, Part.bind_some, hc₁ (f 1 + 1), Part.bind_some,
      hc₂ (f 1 + 1), Part.map_some]
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hp 1, hq 1] at h1
      rw [hp 1, hp, hq] at h2
      have hpq := natPoly_eq_of_two_evals p q h1 h2
      funext n
      rw [hp n, hq n, hpq]
    · intro hfg
      exact ⟨congrFun hfg 1, congrFun hfg (f 1 + 1)⟩

/-! ### Part 4: `k`-automatic functions -/

def runDFAO {Q : Type*} {k : ℕ} (δ : Q → Fin k → Q) (q : Q) (L : List ℕ) : Q :=
  L.foldl (fun s d => if h : d < k then δ s ⟨d, h⟩ else s) q

lemma runDFAO_append {Q : Type*} {k : ℕ} (δ : Q → Fin k → Q) (q : Q) (L₁ L₂ : List ℕ) :
    runDFAO δ q (L₁ ++ L₂) = runDFAO δ (runDFAO δ q L₁) L₂ :=
  List.foldl_append

lemma shorten_run {Q : Type*} [Fintype Q] {k : ℕ} (δ : Q → Fin k → Q) (q : Q)
    (L : List ℕ) (hL : ∀ d ∈ L, d < k) :
    ∃ L' : List ℕ, (∀ d ∈ L', d < k) ∧ L'.length < Fintype.card Q ∧
      runDFAO δ q L' = runDFAO δ q L := by
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h m ih =>
    subst hlen
    by_cases hlt : L.length < Fintype.card Q
    · exact ⟨L, hL, hlt, rfl⟩
    · have hcard : Fintype.card Q < Fintype.card (Fin (L.length + 1)) := by
        simp only [Fintype.card_fin]
        omega
      let f : Fin (L.length + 1) → Q := fun i => runDFAO δ q (L.take i.1)
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hltij : i.1 < j.1 generalizing i j
      · exact this j i hij.symm heq.symm
          (lt_of_le_of_ne (not_lt.mp hltij) (fun h => hij (Fin.ext h.symm)))
      let Lshort := L.take i.1 ++ L.drop j.1
      have hshort_len : Lshort.length < L.length := by
        simp only [Lshort, List.length_append, List.length_take, List.length_drop]
        omega
      have hshort_mem : ∀ d ∈ Lshort, d < k := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact hL d (List.mem_of_mem_take h1)
        · exact hL d (List.mem_of_mem_drop h2)
      have hshort_run : runDFAO δ q Lshort = runDFAO δ q L := by
        dsimp only [f] at heq
        calc runDFAO δ q Lshort
            = runDFAO δ (runDFAO δ q (L.take i.1)) (L.drop j.1) := runDFAO_append _ _ _ _
          _ = runDFAO δ (runDFAO δ q (L.take j.1)) (L.drop j.1) := by rw [heq]
          _ = runDFAO δ q (L.take j.1 ++ L.drop j.1) := (runDFAO_append _ _ _ _).symm
          _ = runDFAO δ q L := by rw [List.take_append_drop]
      obtain ⟨L', hL'mem, hL'len, hL'run⟩ := ih Lshort.length hshort_len Lshort hshort_mem rfl
      exact ⟨L', hL'mem, hL'len, hL'run.trans hshort_run⟩

lemma eq_of_kAutomatic (k S₁ S₂ : ℕ) (hk : 2 ≤ k) (f g : ℕ → ℕ)
    (hf : IsKAutomatic k S₁ f) (hg : IsKAutomatic k S₂ g)
    (hinit : ∀ n < k ^ (S₁ * S₂), f n = g n) :
    f = g := by
  obtain ⟨q₁, δ₁, τ₁, hf⟩ := hf
  obtain ⟨q₂, δ₂, τ₂, hg⟩ := hg
  let δp : (Fin S₁ × Fin S₂) → Fin k → (Fin S₁ × Fin S₂) :=
    fun s d => (δ₁ s.1 d, δ₂ s.2 d)
  have hrun_proj : ∀ (s : Fin S₁ × Fin S₂) (L : List ℕ),
      runDFAO δp s L = (runDFAO δ₁ s.1 L, runDFAO δ₂ s.2 L) := by
    intro s L
    induction L generalizing s with
    | nil => rfl
    | cons d rest ih =>
      simp only [runDFAO, List.foldl_cons] at ih ⊢
      split_ifs with h
      · exact ih (δ₁ s.1 ⟨d, h⟩, δ₂ s.2 ⟨d, h⟩)
      · exact ih s
  by_contra hne
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : 0 < k ^ (S₁ * S₂) := pow_pos (by omega) _
    exact hn (hinit 0 hpos)
  · have hk1 : 1 < k := by omega
    have hdig_ne : Nat.digits k n ≠ [] := by
      intro hemp
      have := Nat.ofDigits_digits k n
      rw [hemp, Nat.ofDigits] at this
      exact hn0 this.symm
    have hrev_ne : (Nat.digits k n).reverse ≠ [] := by
      simp [hdig_ne]
    cases hrev : (Nat.digits k n).reverse with
    | nil => exact hrev_ne hrev
    | cons d₀ rest =>
      have hd₀_lt : d₀ < k := by
        have hmem : d₀ ∈ Nat.digits k n := by
          have : d₀ ∈ (Nat.digits k n).reverse := by rw [hrev]; simp
          exact List.mem_reverse.mp this
        exact Nat.digits_lt_base hk1 hmem
      have hd₀_ne : d₀ ≠ 0 := by
        have hlast := Nat.getLast_digit_ne_zero k hn0
        have heq : (Nat.digits k n).getLast hdig_ne = d₀ := by
          have h1 : (Nat.digits k n).reverse.head hrev_ne = (Nat.digits k n).getLast hdig_ne :=
            List.head_reverse hrev_ne
          rw [← h1]
          simp [hrev]
        rw [← heq]
        exact hlast
      have hrest_lt : ∀ d ∈ rest, d < k := by
        intro d hd
        have hmem : d ∈ Nat.digits k n := by
          have : d ∈ (Nat.digits k n).reverse := by rw [hrev]; exact List.mem_cons_of_mem d₀ hd
          exact List.mem_reverse.mp this
        exact Nat.digits_lt_base hk1 hmem
      let s₁ : Fin S₁ × Fin S₂ := (δ₁ q₁ ⟨d₀, hd₀_lt⟩, δ₂ q₂ ⟨d₀, hd₀_lt⟩)
      obtain ⟨rest', hrest'lt, hrest'len, hrest'run⟩ := shorten_run δp s₁ rest hrest_lt
      have hcard : Fintype.card (Fin S₁ × Fin S₂) = S₁ * S₂ := by
        simp [Fintype.card_prod]
      rw [hcard] at hrest'len
      let L' := (d₀ :: rest').reverse
      let m := Nat.ofDigits k L'
      have hL'lt : ∀ d ∈ L', d < k := by
        intro d hd
        have hmem : d ∈ d₀ :: rest' := List.mem_reverse.mp hd
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact hd₀_lt
        · exact hrest'lt d hr
      have hL'last : ∀ h : L' ≠ [], L'.getLast h ≠ 0 := by
        intro h
        have : L'.getLast h = d₀ := by simp [L']
        rw [this]
        exact hd₀_ne
      have hdig_m : Nat.digits k m = L' := Nat.digits_ofDigits k hk1 L' hL'lt hL'last
      have hrev_m : (Nat.digits k m).reverse = d₀ :: rest' := by
        rw [hdig_m]
        simp [L']
      have hm_lt : m < k ^ (S₁ * S₂) := by
        calc m < k ^ L'.length := Nat.ofDigits_lt_base_pow_length hk1 hL'lt
          _ = k ^ (rest'.length + 1) := by simp [L']
          _ ≤ k ^ (S₁ * S₂) := Nat.pow_le_pow_right (by omega) (by omega)
      have hfm : f m = f n := by
        rw [hf m, hf n]
        unfold evalDFAO
        rw [hrev_m, hrev]
        change τ₁ (runDFAO δ₁ q₁ (d₀ :: rest')) = τ₁ (runDFAO δ₁ q₁ (d₀ :: rest))
        have h1 : runDFAO δp (q₁, q₂) (d₀ :: rest') = runDFAO δp (q₁, q₂) (d₀ :: rest) := by
          simp only [runDFAO, List.foldl_cons, dif_pos hd₀_lt]
          exact hrest'run
        rw [hrun_proj, hrun_proj] at h1
        exact congrArg τ₁ (congrArg Prod.fst h1)
      have hgm : g m = g n := by
        rw [hg m, hg n]
        unfold evalDFAO
        rw [hrev_m, hrev]
        change τ₂ (runDFAO δ₂ q₂ (d₀ :: rest')) = τ₂ (runDFAO δ₂ q₂ (d₀ :: rest))
        have h1 : runDFAO δp (q₁, q₂) (d₀ :: rest') = runDFAO δp (q₁, q₂) (d₀ :: rest) := by
          simp only [runDFAO, List.foldl_cons, dif_pos hd₀_lt]
          exact hrest'run
        rw [hrun_proj, hrun_proj] at h1
        exact congrArg τ₂ (congrArg Prod.snd h1)
      exact hn (by rw [← hfm, ← hgm]; exact hinit m hm_lt)

lemma part4_kAutomatic :
    DecidesOn (fun p : ℕ × ℕ × ℕ => fun f g =>
      2 ≤ p.1 ∧ IsKAutomatic p.1 p.2.1 f ∧ IsKAutomatic p.1 p.2.2 g) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := by
    have hpowStep : Primrec₂ (fun (a : ℕ) (p : ℕ × ℕ) => p.2 * a) :=
      Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    have hrec := Primrec.nat_rec (Primrec.const 1) hpowStep
    refine hrec.of_eq fun a b => ?_
    induction b with
    | zero => rfl
    | succ b ih => simp only [pow_succ, ← ih]
  let B : ℕ × ℕ × ℕ → ℕ := fun p => p.1 ^ (p.2.1 * p.2.2)
  have hB : Computable B :=
    (hpow.comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to_comp
  exact decidesOn_of_prefixBound B hB fun p f g ⟨hk, hf, hg⟩ hinit =>
    eq_of_kAutomatic p.1 p.2.1 p.2.2 hk f g hf hg hinit

/-! ### Part 5: Eventually constant, monotone `{0, 1}`-valued `Primrec₂` family -/

def haltStep (c : Code) (n : ℕ) : ℕ :=
  cond (evaln n c 0).isSome 1 0

lemma primrec₂_haltStep : Primrec₂ haltStep :=
  (Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).cond
      (Primrec.const 1) (Primrec.const 0)

lemma evaln_isSome_mono {c : Code} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (h : (evaln n₁ c 0).isSome = true) : (evaln n₂ c 0).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have hmem : x ∈ evaln n₂ c 0 := evaln_mono hle (show x ∈ evaln n₁ c 0 from hx)
  exact Option.isSome_iff_exists.mpr ⟨x, hmem⟩

lemma haltStep_eq_zero_iff (c : Code) :
    haltStep c = (fun _ => 0) ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro he hd
    obtain ⟨n, hn⟩ := evaln_complete.mp (Part.get_mem hd)
    change evaln n c 0 = some _ at hn
    have bad := congrFun he n
    simp [haltStep, hn] at bad
  · intro hn
    funext n
    unfold haltStep
    cases e : evaln n c 0 with
    | none => rfl
    | some x => exact (hn (evaln_sound (show x ∈ evaln n c 0 from e)).1).elim

lemma part5_eventuallyConstant :
    ∃ F : Code → ℕ → ℕ, Primrec₂ F ∧
      (∀ c, Monotone (F c) ∧ (∀ n, F c n ≤ 1) ∧ ∃ N, ∀ n, N ≤ n → F c n = F c N) ∧
      ¬ ComputablePred (fun c => F c = fun _ => 0) := by
  refine ⟨haltStep, primrec₂_haltStep, ?_, ?_⟩
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · intro n₁ n₂ hle
      unfold haltStep
      cases h1 : (evaln n₁ c 0).isSome with
      | false => simp
      | true => simp [evaln_isSome_mono hle h1]
    · intro n
      unfold haltStep
      cases (evaln n c 0).isSome <;> decide
    · by_cases h : ∃ N, (evaln N c 0).isSome = true
      · obtain ⟨N, hN⟩ := h
        refine ⟨N, fun n hn => ?_⟩
        simp [haltStep, hN, evaln_isSome_mono hn hN]
      · have h' : ∀ N, (evaln N c 0).isSome ≠ true := not_exists.mp h
        refine ⟨0, fun n _ => ?_⟩
        have h0 : (evaln 0 c 0).isSome = false := Bool.eq_false_iff.mpr (h' 0)
        have hn' : (evaln n c 0).isSome = false := Bool.eq_false_iff.mpr (h' n)
        simp [haltStep, h0, hn']
  · intro h
    exact ComputablePred.halting_problem 0 (h.not.of_eq fun c => by
      rw [haltStep_eq_zero_iff, not_not])

/-! ### Part 6: Integer polynomial functions `ℤ[X]` of unknown degree -/

def polyProdAux (c : Code) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => polyProdAux c n m * cond (evaln m c 0).isSome 1 (n - m)

def haltPoly (c : Code) (n : ℕ) : ℕ :=
  cond (evaln n c 0).isSome (polyProdAux c n n) 0

lemma polyProdAux_eq_prod (c : Code) (n m : ℕ) :
    polyProdAux c n m = ∏ j ∈ Finset.range m, cond (evaln j c 0).isSome 1 (n - j) := by
  induction m with
  | zero => simp [polyProdAux]
  | succ m ih =>
    rw [polyProdAux, Finset.prod_range_succ, ih]

lemma primrec₂_haltPoly : Primrec₂ haltPoly := by
  have hstep : Primrec₂ (fun (a : Code × ℕ) (p : ℕ × ℕ) =>
      p.2 * cond (evaln p.1 a.1 0).isSome 1 (a.2 - p.1)) := by
    have hcond : Primrec (fun x : (Code × ℕ) × (ℕ × ℕ) =>
        cond (evaln x.2.1 x.1.1 0).isSome 1 (x.1.2 - x.2.1)) :=
      (Primrec.option_isSome.comp (primrec_evaln.comp
        (((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.const 0)))).cond
        (Primrec.const 1)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    exact Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) hcond
  have haux : Primrec (fun a : Code × ℕ => polyProdAux a.1 a.2 a.2) := by
    have hrec2 := Primrec.nat_rec (Primrec.const 1) hstep
    have hrec := hrec2.comp Primrec.id Primrec.snd
    have haux_eq : ∀ (c : Code) (n m : ℕ),
        Nat.rec (motive := fun _ => ℕ) 1
          (fun k IH => IH * cond (evaln k c 0).isSome 1 (n - k)) m =
        polyProdAux c n m := by
      intro c n m
      induction m with
      | zero => rfl
      | succ m ih => simp only [polyProdAux, ih]
    exact hrec.of_eq fun a => haux_eq a.1 a.2 a.2
  exact (Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).cond haux (Primrec.const 0)

lemma part6_intPolynomial :
    ∃ P : Code → ℕ → ℕ, Primrec₂ P ∧
      (∀ c, ∃ p : Polynomial ℤ, ∀ n : ℕ, (P c n : ℤ) = p.eval (n : ℤ)) ∧
      ¬ ComputablePred (fun c => P c = fun _ => 0) := by
  classical
  refine ⟨haltPoly, primrec₂_haltPoly, ?_, ?_⟩
  · intro c
    by_cases h : ∃ k, (evaln k c 0).isSome = true
    · set k := Nat.find h
      have hk_true : (evaln k c 0).isSome = true := Nat.find_spec h
      have hk_min : ∀ j < k, (evaln j c 0).isSome = false := fun j hj =>
        Bool.eq_false_iff.mpr (Nat.find_min h hj)
      refine ⟨∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℤ)), fun n => ?_⟩
      rw [Polynomial.eval_prod]
      by_cases hnk : n < k
      · have hfn : (evaln n c 0).isSome = false := hk_min n hnk
        simp only [haltPoly, hfn, Bool.cond_false, Nat.cast_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)
      · have hnk' : k ≤ n := not_lt.mp hnk
        have htn : (evaln n c 0).isSome = true := evaln_isSome_mono hnk' hk_true
        simp only [haltPoly, htn, Bool.cond_true, polyProdAux_eq_prod]
        rw [Nat.cast_prod]
        have hsplit : ∏ j ∈ Finset.range n,
            ((cond (evaln j c 0).isSome 1 (n - j) : ℕ) : ℤ) =
            ∏ j ∈ Finset.range k, ((cond (evaln j c 0).isSome 1 (n - j) : ℕ) : ℤ) := by
          symm
          refine Finset.prod_subset (Finset.range_mono hnk') fun j hj1 hj2 => ?_
          rw [Finset.mem_range] at hj1 hj2
          have hge : k ≤ j := by omega
          simp [evaln_isSome_mono hge hk_true]
        rw [hsplit]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [hk_min j hj, Bool.cond_false, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Nat.cast_sub (by omega)
    · have h' : ∀ k, (evaln k c 0).isSome ≠ true := not_exists.mp h
      refine ⟨0, fun n => ?_⟩
      have hn : (evaln n c 0).isSome = false := Bool.eq_false_iff.mpr (h' n)
      simp [haltPoly, hn]
  · intro hpred
    refine ComputablePred.halting_problem 0 (hpred.not.of_eq fun c => ?_)
    constructor
    · intro hne
      by_contra hnd
      apply hne
      funext n
      unfold haltPoly
      cases e : evaln n c 0 with
      | none => rfl
      | some x => exact (hnd (evaln_sound (show x ∈ evaln n c 0 from e)).1).elim
    · intro hd he
      have hex : ∃ k, (evaln k c 0).isSome = true := by
        obtain ⟨k, hk⟩ := evaln_complete.mp (Part.get_mem hd)
        exact ⟨k, Option.isSome_iff_exists.mpr ⟨_, hk⟩⟩
      set k := Nat.find hex
      have hk_true : (evaln k c 0).isSome = true := Nat.find_spec hex
      have hk_min : ∀ j < k, (evaln j c 0).isSome = false := fun j hj =>
        Bool.eq_false_iff.mpr (Nat.find_min hex hj)
      have hpos : 0 < haltPoly c k := by
        simp only [haltPoly, hk_true, Bool.cond_true, polyProdAux_eq_prod]
        refine Finset.prod_pos fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [hk_min j hj, Bool.cond_false]
        omega
      have bad := congrFun he k
      omega

/-! ### Part 7: Primitive recursive program codes (`IsPrimCode`) -/

lemma computes_pair {cf cg : Code} {f g : ℕ → ℕ} (hcf : Computes cf f) (hcg : Computes cg g) :
    Computes (.pair cf cg) (fun n => Nat.pair (f n) (g n)) := by
  intro n
  change (Nat.pair <$> cf.eval n <*> cg.eval n) = Part.some (Nat.pair (f n) (g n))
  rw [hcf n, hcg n]
  change (Nat.pair <$> (pure (f n) : Part ℕ) <*> pure (g n)) = pure (Nat.pair (f n) (g n))
  rw [map_pure, seq_pure, map_pure]

lemma computes_comp {cf cg : Code} {f g : ℕ → ℕ} (hcf : Computes cf f) (hcg : Computes cg g) :
    Computes (.comp cf cg) (fun n => f (g n)) := by
  intro n
  change (cg.eval n).bind (fun x => cf.eval x) = Part.some (f (g n))
  rw [hcg n, Part.bind_some, hcf (g n)]

lemma computes_prec {cf cg : Code} {f g : ℕ → ℕ} (hcf : Computes cf f) (hcg : Computes cg g) :
    Computes (.prec cf cg)
      (Nat.unpaired fun z n => Nat.rec (f z) (fun y IH => g (Nat.pair z (Nat.pair y IH))) n) := by
  intro n
  simp only [Code.eval, Nat.unpaired]
  generalize (Nat.unpair n).1 = a
  generalize (Nat.unpair n).2 = m
  induction m with
  | zero => exact hcf a
  | succ m ih =>
    change (Nat.rec (motive := fun _ => Part ℕ) (cf.eval a)
      (fun y IH => do
        let i ← IH
        cg.eval (Nat.pair a (Nat.pair y i))) m >>=
      fun i => cg.eval (Nat.pair a (Nat.pair m i))) =
      Part.some (g (Nat.pair a (Nat.pair m
        (Nat.rec (f a) (fun y IH => g (Nat.pair a (Nat.pair y IH))) m))))
    rw [ih]
    change (Part.some _).bind (fun i => cg.eval (Nat.pair a (Nat.pair m i))) = _
    rw [Part.bind_some, hcg _]

lemma isPrimCode_computes_primrec (c : Code) (hc : IsPrimCode c) :
    ∃ f : ℕ → ℕ, Nat.Primrec f ∧ Computes c f := by
  induction c with
  | zero => exact ⟨fun _ => 0, Nat.Primrec.zero, fun _ => rfl⟩
  | succ => exact ⟨Nat.succ, Nat.Primrec.succ, fun _ => rfl⟩
  | left => exact ⟨fun n => (Nat.unpair n).1, Nat.Primrec.left, fun _ => rfl⟩
  | right => exact ⟨fun n => (Nat.unpair n).2, Nat.Primrec.right, fun _ => rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨f, hf, hcf⟩ := ihf hc.1
    obtain ⟨g, hg, hcg⟩ := ihg hc.2
    exact ⟨fun n => Nat.pair (f n) (g n), hf.pair hg, computes_pair hcf hcg⟩
  | comp cf cg ihf ihg =>
    obtain ⟨f, hf, hcf⟩ := ihf hc.1
    obtain ⟨g, hg, hcg⟩ := ihg hc.2
    exact ⟨fun n => f (g n), hf.comp hg, computes_comp hcf hcg⟩
  | prec cf cg ihf ihg =>
    obtain ⟨f, hf, hcf⟩ := ihf hc.1
    obtain ⟨g, hg, hcg⟩ := ihg hc.2
    exact ⟨_, hf.prec hg, computes_prec hcf hcg⟩
  | rfind' _ => exact hc.elim

lemma primrec_iff_isPrimCode (f : ℕ → ℕ) :
    Nat.Primrec f ↔ ∃ c : Code, IsPrimCode c ∧ Computes c f := by
  constructor
  · intro hf
    induction hf with
    | zero => exact ⟨.zero, trivial, fun _ => rfl⟩
    | succ => exact ⟨.succ, trivial, fun _ => rfl⟩
    | left => exact ⟨.left, trivial, fun _ => rfl⟩
    | right => exact ⟨.right, trivial, fun _ => rfl⟩
    | pair _ _ ihf ihg =>
      obtain ⟨cf, hpf, hcf⟩ := ihf
      obtain ⟨cg, hpg, hcg⟩ := ihg
      exact ⟨.pair cf cg, ⟨hpf, hpg⟩, computes_pair hcf hcg⟩
    | comp _ _ ihf ihg =>
      obtain ⟨cf, hpf, hcf⟩ := ihf
      obtain ⟨cg, hpg, hcg⟩ := ihg
      exact ⟨.comp cf cg, ⟨hpf, hpg⟩, computes_comp hcf hcg⟩
    | prec _ _ ihf ihg =>
      obtain ⟨cf, hpf, hcf⟩ := ihf
      obtain ⟨cg, hpg, hcg⟩ := ihg
      exact ⟨.prec cf cg, ⟨hpf, hpg⟩, computes_prec hcf hcg⟩
  · rintro ⟨c, hpc, hcf⟩
    obtain ⟨f', hf', hcf'⟩ := isPrimCode_computes_primrec c hpc
    have heq : f = f' := funext fun n => Part.some_injective ((hcf n).symm.trans (hcf' n))
    rw [heq]
    exact hf'

lemma isPrimCode_const (k : ℕ) : IsPrimCode (Code.const k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih⟩

lemma computes_const (k : ℕ) : Computes (Code.const k) (fun _ => k) :=
  fun m => Code.eval_const k m

lemma part7_primCode :
    (∀ f : ℕ → ℕ, Nat.Primrec f ↔ ∃ c : Code, IsPrimCode c ∧ Computes c f) ∧
      ¬ ∃ dec : Code →. Bool, Partrec dec ∧
        ∀ (c : Code) (f : ℕ → ℕ),
          IsPrimCode c → Computes c f →
          ∃ b : Bool, dec c = Part.some b ∧ (b = true ↔ f = fun _ => 0) := by
  classical
  refine ⟨primrec_iff_isPrimCode, ?_⟩
  rintro ⟨dec, hdec, hspec⟩
  let F_nat : ℕ → ℕ := fun p =>
    match Encodable.decode (α := Code) (Nat.unpair p).1 with
    | none => 0
    | some c => haltStep c (Nat.unpair p).2
  have hF_nat_prim : Nat.Primrec F_nat := by
    have hdec_code : Primrec (fun p : ℕ => Encodable.decode (α := Code) (Nat.unpair p).1) :=
      (Primrec.decode (α := Code)).comp (Primrec.fst.comp Primrec.unpair)
    have hbranch : Primrec₂ (fun (p : ℕ) (c : Code) => haltStep c (Nat.unpair p).2) :=
      primrec₂_haltStep.comp Primrec.snd ((Primrec.snd.comp Primrec.unpair).comp Primrec.fst)
    have hprim : Primrec F_nat :=
      Primrec.option_casesOn hdec_code (Primrec.const 0) hbranch
    exact Primrec.nat_iff.mp hprim
  obtain ⟨eF, heF_prim, heF_comp⟩ := (primrec_iff_isPrimCode F_nat).mp hF_nat_prim
  obtain ⟨idCode, hid_prim, hid_comp⟩ := (primrec_iff_isPrimCode id).mp Nat.Primrec.id
  let embed : Code → Code := fun c => .comp eF (.pair (Code.const (Encodable.encode c)) idCode)
  have hembed_prim : Primrec embed :=
    primrec₂_comp.comp (Primrec.const eF)
      (primrec₂_pair.comp (primrec_const.comp Primrec.encode) (Primrec.const idCode))
  have hembed_isPrim : ∀ c, IsPrimCode (embed c) := fun c =>
    ⟨heF_prim, ⟨isPrimCode_const _, hid_prim⟩⟩
  have hembed_comp : ∀ c, Computes (embed c) (haltStep c) := by
    intro c
    have h1 := computes_comp heF_comp
      (computes_pair (computes_const (Encodable.encode c)) hid_comp)
    intro n
    rw [h1 n]
    simp only [F_nat, id, Nat.unpair_pair, Encodable.encodek]
  have hpart : Partrec (fun c : Code => dec (embed c)) := hdec.comp hembed_prim.to_comp
  have hcomp : Computable (fun c : Code => decide (haltStep c = fun _ => 0)) := by
    refine hpart.of_eq fun c => ?_
    obtain ⟨b, hb, hiff⟩ := hspec (embed c) (haltStep c) (hembed_isPrim c) (hembed_comp c)
    rw [hb]
    congr 1
    cases b with
    | false =>
      symm
      exact decide_eq_false (fun h => Bool.false_ne_true (hiff.mpr h))
    | true =>
      symm
      exact decide_eq_true (hiff.mp rfl)
  have hpred : ComputablePred (fun c : Code => haltStep c = fun _ => 0) :=
    hcomp.computablePred.of_eq fun c => by simp
  exact ComputablePred.halting_problem 0 (hpred.not.of_eq fun c => by
    rw [haltStep_eq_zero_iff, not_not])

end OMA.P_mo_388726_c3

theorem OMA.solution : type_of% @OMA.S_mo_388726_c3.main :=
  ⟨fun ι _ F G hf hg =>
      ⟨OMA.P_mo_388726_c3.part1_prefix ι F G hf hg,
       OMA.P_mo_388726_c3.part1_single ι F G hf hg⟩,
   OMA.P_mo_388726_c3.part2_linearRecurrent,
   OMA.P_mo_388726_c3.part3_natPolynomial,
   OMA.P_mo_388726_c3.part4_kAutomatic,
   OMA.P_mo_388726_c3.part5_eventuallyConstant,
   OMA.P_mo_388726_c3.part6_intPolynomial,
   OMA.P_mo_388726_c3.part7_primCode⟩
