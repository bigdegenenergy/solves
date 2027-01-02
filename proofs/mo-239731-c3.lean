import OMAStatements.S_mo_239731_c3
import Mathlib

/-!
Proof of `OMA.S_mo_239731_c3.main`:
  `(∑_{1 ≤ N ≤ x} h*_{-4N}) / x^(3/2) → 10 / (9 * π)` as `x → ∞`.

Method:
1. Finiteness of `FormSet N` and reduction of `∑_{1 ≤ N ≤ M} hstar N` to `2 * |A M|` where
   `A M` counts positive integer triples `(a, b, c)` with `0 < a < c`, `0 < b`, `2b ≤ a`,
   `a c ≤ M + b^2`, `gcd(b, c) = 1`, and `¬ (2 ∣ a ∧ 2 ∣ c)`.
   (The bounding-box inequality `3 a^2 < 4 N` and the Moebius inversion step build on the
   preparatory identities from `mo-239731-c2`.)
2. Moebius inversion on `gcd(b, c) = 1` expresses `|A M|` via a unified lattice-point count
   `L M p q r`.
3. A uniform tail bound for `L M 1 d d` bounds `∑_{d > D} L M 1 d d / M^(3/2)` by
   `1 / D + 4 / M^(1/4)`.
4. For fixed `p, q, r ≥ 1`, summing over `c1` and `b1` in closed form reduces
   `L M p q r / M^(3/2)` to a 1D Riemann sum of an antitone function `g` with explicit
   antiderivative `G`, giving limit `π / (9 p q r)`.
5. Evaluating `∑_{d ≥ 1} μ(d) * coeff(d) = 5 / π^2` from `∑ 1/n^2 = π^2 / 6` yields the
   constant `(2 π / 9) * (5 / π^2) = 10 / (9 π)`.
-/

open Filter Topology ArithmeticFunction Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace OMA.P_mo_239731_c3

open OMA.S_mo_239731_c3

/-! Part 1: Finiteness and reduction to positive natural triples -/

lemma formSet_subset_box (N : ℕ) :
    FormSet N ⊆
      ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
        Finset.Icc 1 ((N : ℤ) + (N : ℤ) ^ 2)) : Finset (ℤ × ℤ × ℤ)) := by
  intro ⟨a, b, c⟩ hf
  rcases hf with ⟨⟨ha, hac, hb⟩, _, hdet, _⟩
  dsimp only at ha hac hb hdet
  have hba := abs_le.mp hb
  have hb2 : 4 * b ^ 2 ≤ a ^ 2 := by nlinarith
  have ha2 : a ^ 2 < a * c := by nlinarith
  have h3a : 3 * a ^ 2 < 4 * (N : ℤ) := by nlinarith
  have haN : a ≤ (N : ℤ) := by nlinarith
  have hbN1 : -(N : ℤ) ≤ b := by nlinarith
  have hbN2 : b ≤ (N : ℤ) := by nlinarith
  have hc1 : 1 ≤ c := by omega
  have hc2 : c ≤ (N : ℤ) + (N : ℤ) ^ 2 := by nlinarith
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, haN⟩, ⟨hbN1, hbN2⟩, ⟨hc1, hc2⟩⟩

lemma formSet_finite (N : ℕ) : (FormSet N).Finite :=
  (Finset.finite_toSet _).subset (formSet_subset_box N)

lemma gcd_prim_and_bc_iff (a b c : ℤ) :
    Int.gcd (Int.gcd a (2 * b) : ℤ) c = 1 ∧ Int.gcd b c = 1 ↔
      Int.gcd b c = 1 ∧ ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ c) := by
  constructor
  · rintro ⟨hprim, hbc⟩
    refine ⟨hbc, ?_⟩
    rintro ⟨ha, hc⟩
    have h2ab : (2 : ℤ) ∣ (Int.gcd a (2 * b) : ℤ) :=
      Int.dvd_coe_gcd ha (dvd_mul_right 2 b)
    have h2g : (2 : ℤ) ∣ (Int.gcd (Int.gcd a (2 * b) : ℤ) c : ℤ) :=
      Int.dvd_coe_gcd h2ab hc
    rw [hprim] at h2g
    omega
  · rintro ⟨hbc, hnot⟩
    refine ⟨?_, hbc⟩
    by_contra hne
    set g := Int.gcd (Int.gcd a (2 * b) : ℤ) c
    have hg0 : g ≠ 0 := by
      intro hz
      have h1 : (Int.gcd a (2 * b) : ℤ) = 0 ∧ c = 0 := Int.gcd_eq_zero_iff.mp hz
      have h2 : a = 0 ∧ 2 * b = 0 := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp h1.1)
      have hb0 : b = 0 := by omega
      rw [hb0, h1.2] at hbc
      simp at hbc
    have hg2 : 2 ≤ g := by omega
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
    have hpgz : (p : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr hpg
    have hpa : (p : ℤ) ∣ a :=
      (hpgz.trans (Int.gcd_dvd_left ..)).trans (Int.gcd_dvd_left ..)
    have hp2b : (p : ℤ) ∣ 2 * b :=
      (hpgz.trans (Int.gcd_dvd_left ..)).trans (Int.gcd_dvd_right ..)
    have hpc : (p : ℤ) ∣ c := hpgz.trans (Int.gcd_dvd_right ..)
    by_cases hp2 : p = 2
    · subst hp2
      exact hnot ⟨hpa, hpc⟩
    · have hp2b_nat : p ∣ 2 * b.natAbs := by
        have := Int.natCast_dvd.mp hp2b
        simpa [Int.natAbs_mul] using this
      have hpb_nat : p ∣ b.natAbs := by
        rcases hp.dvd_mul.mp hp2b_nat with h | h
        · exfalso
          have := Nat.le_of_dvd (by norm_num) h
          have := hp.two_le
          omega
        · exact h
      have hpc_nat : p ∣ c.natAbs := Int.natCast_dvd.mp hpc
      have hpbc : p ∣ Int.gcd b c := Nat.dvd_gcd hpb_nat hpc_nat
      rw [hbc] at hpbc
      exact hp.not_dvd_one hpbc

def boxA (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 (M + M ^ 2)

def A (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (boxA M).filter fun t =>
    t.1 < t.2.2 ∧ 2 * t.2.1 ≤ t.1 ∧ t.1 * t.2.2 ≤ M + t.2.1 ^ 2 ∧
    Nat.gcd t.2.1 t.2.2 = 1 ∧ ¬ (2 ∣ t.1 ∧ 2 ∣ t.2.2)

lemma triple_bounds_nat {M a b c : ℕ} (ha : 0 < a) (hac : a < c) (hb : 0 < b)
    (hba : 2 * b ≤ a) (hdet : a * c ≤ M + b ^ 2) :
    3 * a ^ 2 < 4 * M ∧ a ≤ 2 * M ∧ b ≤ M ∧ c ≤ M + M ^ 2 := by
  have hb2 : 4 * b ^ 2 ≤ a ^ 2 := by nlinarith
  have ha2 : a ^ 2 < a * c := by nlinarith
  have h3a : 3 * a ^ 2 < 4 * M := by nlinarith
  have haM : a ≤ 2 * M := by nlinarith
  have hbM : b ≤ M := by omega
  have hcM : c ≤ M + M ^ 2 := by nlinarith
  exact ⟨h3a, haM, hbM, hcM⟩

lemma mem_A {M a b c : ℕ} :
    (a, b, c) ∈ A M ↔
      0 < a ∧ a < c ∧ 0 < b ∧ 2 * b ≤ a ∧ a * c ≤ M + b ^ 2 ∧
      Nat.gcd b c = 1 ∧ ¬ (2 ∣ a ∧ 2 ∣ c) := by
  simp only [A, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨_, _⟩⟩, h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h1, by omega, h2, h3, h4, h5⟩
  · rintro ⟨ha, hac, hb, hba, hdet, hgcd, hpar⟩
    obtain ⟨_, haM, hbM, hcM⟩ := triple_bounds_nat ha hac hb hba hdet
    exact ⟨⟨⟨by omega, haM⟩, ⟨by omega, hbM⟩, ⟨by omega, hcM⟩⟩, hac, hba, hdet, hgcd, hpar⟩

lemma sum_hstar_eq_two_mul_card_A (M : ℕ) :
    ∑ N ∈ Finset.Icc 1 M, hstar N = 2 * (A M).card := by
  classical
  set FBox : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) M ×ˢ
      Finset.Icc 1 ((M : ℤ) + (M : ℤ) ^ 2)
  have hcard_N : ∀ N ∈ Finset.Icc 1 M,
      hstar N = (FBox.filter fun f => f ∈ FormSet N).card := by
    intro N hN
    rcases Finset.mem_Icc.mp hN with ⟨_, hNM⟩
    have hsub : FormSet N ⊆ (FBox : Set (ℤ × ℤ × ℤ)) := by
      intro f hf
      have hf' := formSet_subset_box N hf
      simp only [FBox, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hf' ⊢
      have hNMz : (N : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hNM
      have hsq : (N : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
      exact ⟨⟨hf'.1.1, hf'.1.2.trans hNMz⟩, ⟨by linarith [hf'.2.1.1], hf'.2.1.2.trans hNMz⟩,
        ⟨hf'.2.2.1, by linarith [hf'.2.2.2]⟩⟩
    have heq : FormSet N = ((FBox.filter fun f => f ∈ FormSet N) : Set (ℤ × ℤ × ℤ)) := by
      ext f
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun hf => ⟨hsub hf, hf⟩, fun h => h.2⟩
    rw [hstar]
    calc (FormSet N).ncard
        = ((FBox.filter fun f => f ∈ FormSet N) : Set (ℤ × ℤ × ℤ)).ncard := congrArg Set.ncard heq
      _ = (FBox.filter fun f => f ∈ FormSet N).card := Set.ncard_coe_finset _
  rw [Finset.sum_congr rfl hcard_N]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ)
      (fun N => FBox.filter fun f => f ∈ FormSet N) := by
    intro N₁ _ N₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have h1 := (Finset.mem_filter.mp hf₁).2.2.2.1
    have h2 := (Finset.mem_filter.mp hf₂).2.2.2.1
    exact hne (by omega)
  rw [← Finset.card_biUnion hdisj]
  set S := (Finset.Icc 1 M).biUnion (fun N => FBox.filter fun f => f ∈ FormSet N)
  have htwo : 2 * (A M).card = ((Finset.univ : Finset Bool) ×ˢ A M).card := by
    rw [Finset.card_product]
    simp
  rw [htwo]
  symm
  refine Finset.card_bij
    (fun p _ => (((p.2.1 : ℤ), if p.1 then (p.2.2.1 : ℤ) else -(p.2.2.1 : ℤ), (p.2.2.2 : ℤ))))
    ?_ ?_ ?_
  · rintro ⟨flag, a, b, c⟩ hp
    have hmem : (a, b, c) ∈ A M := (Finset.mem_product.mp hp).2
    obtain ⟨ha, hac, hb, hba, hdet, hgcd, hpar⟩ := mem_A.mp hmem
    set b' : ℤ := if flag then (b : ℤ) else -(b : ℤ)
    have hb'_sq : b' ^ 2 = (b : ℤ) ^ 2 := by cases flag <;> simp [b']
    have hb'_abs : |2 * b'| ≤ (a : ℤ) := by
      cases flag
      · simp only [b', Bool.false_eq_true, ↓reduceIte, mul_neg, abs_neg]
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hba
      · simp only [b', ↓reduceIte]
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hba
    have hdet_pos : 0 < (a : ℤ) * (c : ℤ) - b' ^ 2 := by
      rw [hb'_sq]
      have : (b : ℤ) ^ 2 < (a : ℤ) * (c : ℤ) := by nlinarith
      omega
    set N : ℕ := ((a : ℤ) * (c : ℤ) - b' ^ 2).toNat
    have hNz : (N : ℤ) = (a : ℤ) * (c : ℤ) - b' ^ 2 := Int.toNat_of_nonneg hdet_pos.le
    have hN_mem : N ∈ Finset.Icc 1 M := by
      rw [Finset.mem_Icc]
      have hdetz : (a : ℤ) * (c : ℤ) ≤ (M : ℤ) + (b : ℤ) ^ 2 := by exact_mod_cast hdet
      omega
    have hgcd_bc : Int.gcd b' (c : ℤ) = 1 := by
      cases flag <;> simp [b', Int.gcd, hgcd]
    have hpar_z : ¬ ((2 : ℤ) ∣ (a : ℤ) ∧ (2 : ℤ) ∣ (c : ℤ)) := by
      intro h
      exact hpar ⟨Int.natCast_dvd_natCast.mp h.1, Int.natCast_dvd_natCast.mp h.2⟩
    have hprim : IsPrimitive ((a : ℤ), b', (c : ℤ)) :=
      ((gcd_prim_and_bc_iff (a : ℤ) b' (c : ℤ)).mpr ⟨hgcd_bc, hpar_z⟩).1
    have hform : ((a : ℤ), b', (c : ℤ)) ∈ FormSet N :=
      ⟨⟨by dsimp; omega, by dsimp; omega, hb'_abs⟩, hprim, hNz.symm, hgcd_bc⟩
    refine Finset.mem_biUnion.mpr ⟨N, hN_mem, Finset.mem_filter.mpr ⟨?_, hform⟩⟩
    have hsub := formSet_subset_box N hform
    simp only [FBox, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hsub ⊢
    have hNMz : (N : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hN_mem).2
    have hsq : (N : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
    exact ⟨⟨hsub.1.1, hsub.1.2.trans hNMz⟩, ⟨by linarith [hsub.2.1.1], hsub.2.1.2.trans hNMz⟩,
      ⟨hsub.2.2.1, by linarith [hsub.2.2.2]⟩⟩
  · rintro ⟨f1, a1, b1, c1⟩ hp1 ⟨f2, a2, b2, c2⟩ hp2 heq
    have hb1 : 0 < b1 := (mem_A.mp (Finset.mem_product.mp hp1).2).2.2.1
    have hb2 : 0 < b2 := (mem_A.mp (Finset.mem_product.mp hp2).2).2.2.1
    simp only [Prod.mk.injEq] at heq
    have ha_eq : a1 = a2 := by omega
    have hc_eq : c1 = c2 := by omega
    have hfb : f1 = f2 ∧ b1 = b2 := by
      cases f1 <;> cases f2 <;> simp at heq
      · exact ⟨rfl, by omega⟩
      · omega
      · omega
      · exact ⟨rfl, by omega⟩
    rcases hfb with ⟨rfl, rfl⟩
    rw [ha_eq, hc_eq]
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨N, hN_mem, hf_filt⟩ := Finset.mem_biUnion.mp hf
    have hform : (a, b, c) ∈ FormSet N := (Finset.mem_filter.mp hf_filt).2
    rcases hform with ⟨⟨ha, hac, hba⟩, hprim, hdet, hbc⟩
    dsimp only at ha hac hba hdet hbc
    have hNM : N ≤ M := (Finset.mem_Icc.mp hN_mem).2
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0] at hbc
      have hc2 : 2 ≤ c.natAbs := by omega
      simp [Int.gcd] at hbc
      omega
    have hpar_z : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ c) :=
      ((gcd_prim_and_bc_iff a b c).mp ⟨hprim, hbc⟩).2
    set flag : Bool := decide (0 < b)
    set an : ℕ := a.toNat
    set bn : ℕ := b.natAbs
    set cn : ℕ := c.toNat
    have haz : (an : ℤ) = a := Int.toNat_of_nonneg ha.le
    have hcz : (cn : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have hbz : (if flag then (bn : ℤ) else -(bn : ℤ)) = b := by
      by_cases hbp : 0 < b
      · simp only [flag, hbp, decide_true, ↓reduceIte, bn]
        exact Int.natAbs_of_nonneg hbp.le
      · have hbn : b < 0 := by omega
        simp only [flag, hbp, decide_false, Bool.false_eq_true, ↓reduceIte, bn]
        omega
    have hmemA : (an, bn, cn) ∈ A M := by
      rw [mem_A]
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · have h2 : (2 * bn : ℤ) ≤ (an : ℤ) := by
          rw [haz]
          have hbn : (bn : ℤ) = |b| := Int.natCast_natAbs b
          have habs : |2 * b| = 2 * |b| := by rw [abs_mul]; norm_num
          rw [hbn]
          linarith
        exact_mod_cast h2
      · have hb2z : (bn : ℤ) ^ 2 = b ^ 2 := by
          have : (bn : ℤ) = |b| := Int.natCast_natAbs b
          rw [this, sq_abs]
        have hdet' : (an : ℤ) * (cn : ℤ) ≤ (M : ℤ) + (bn : ℤ) ^ 2 := by
          rw [haz, hcz, hb2z]
          have : (N : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hNM
          linarith
        exact_mod_cast hdet'
      · simpa [Int.gcd, bn, ← hcz] using hbc
      · rintro ⟨h2a, h2c⟩
        exact hpar_z ⟨by rw [← haz]; exact Int.natCast_dvd_natCast.mpr h2a,
          by rw [← hcz]; exact Int.natCast_dvd_natCast.mpr h2c⟩
    refine ⟨(flag, (an, bn, cn)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmemA⟩, ?_⟩
    simp [haz, hbz, hcz]

/-! Part 2: Unified lattice count `L M p q r` and Moebius inversion -/

def LBox (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 (M + M ^ 2)

def LSet (M p q r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (LBox M).filter fun t =>
    p * t.1 < r * t.2.2 ∧ 2 * q * t.2.1 ≤ p * t.1 ∧
    (p * t.1) * (r * t.2.2) ≤ M + (q * t.2.1) ^ 2

def L (M p q r : ℕ) : ℕ := (LSet M p q r).card

lemma mem_LSet {M p q r a1 b1 c1 : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (a1, b1, c1) ∈ LSet M p q r ↔
      0 < a1 ∧ 0 < b1 ∧ 0 < c1 ∧
      p * a1 < r * c1 ∧ 2 * q * b1 ≤ p * a1 ∧
      (p * a1) * (r * c1) ≤ M + (q * b1) ^ 2 := by
  simp only [LSet, LBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, h1, h2, h3⟩
    exact ⟨by omega, by omega, by omega, h1, h2, h3⟩
  · rintro ⟨ha, hb, hc, h1, h2, h3⟩
    obtain ⟨_, haM, hbM, hcM⟩ :=
      triple_bounds_nat (a := p * a1) (b := q * b1) (c := r * c1)
        (Nat.mul_pos hp ha) h1 (Nat.mul_pos hq hb) (by linarith) h3
    have ha1M : a1 ≤ 2 * M := (Nat.le_mul_of_pos_left a1 hp).trans haM
    have hb1M : b1 ≤ M := (Nat.le_mul_of_pos_left b1 hq).trans hbM
    have hc1M : c1 ≤ M + M ^ 2 := (Nat.le_mul_of_pos_left c1 hr).trans hcM
    exact ⟨⟨⟨by omega, ha1M⟩, ⟨by omega, hb1M⟩, ⟨by omega, hc1M⟩⟩, h1, h2, h3⟩

def T0 (M d : ℕ) : ℕ := L M 1 d d

def T2 (M d : ℕ) : ℕ := if 2 ∣ d then L M 2 d d else L M 2 d (2 * d)

lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma card_A_eq_moebius (M : ℕ) :
    ((A M).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, (μ d : ℤ) * ((T0 M d : ℤ) - (T2 M d : ℤ)) := by
  set U : Finset (ℕ × ℕ × ℕ) :=
    (boxA M).filter fun t =>
      t.1 < t.2.2 ∧ 2 * t.2.1 ≤ t.1 ∧ t.1 * t.2.2 ≤ M + t.2.1 ^ 2 ∧
      ¬ (2 ∣ t.1 ∧ 2 ∣ t.2.2)
  have hA_eq : A M = U.filter fun t => Nat.gcd t.2.1 t.2.2 = 1 := by
    ext t
    simp only [A, U, Finset.mem_filter]
    tauto
  rw [hA_eq, Finset.card_filter]
  push_cast
  have hmoeb_U : ∀ t ∈ U,
      (if Nat.gcd t.2.1 t.2.2 = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ Finset.Icc 1 M, if d ∣ t.2.1 ∧ d ∣ t.2.2 then (μ d : ℤ) else 0 := by
    intro ⟨a, b, c⟩ ht
    have hbc_box := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbc_box.1).1
    have hbM : b ≤ M := (Finset.mem_Icc.mp hbc_box.1).2
    set g := Nat.gcd b c
    have hg0 : g ≠ 0 := by
      intro hz
      have := (Nat.gcd_eq_zero_iff.mp hz).1
      omega
    have hgM : g ≤ M := (Nat.gcd_le_left c (by omega : 0 < b)).trans hbM
    have hfilt : (Finset.Icc 1 M).filter (fun d => d ∣ b ∧ d ∣ c) = g.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, g, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, hdb, hdc⟩
        exact ⟨⟨hdb, hdc⟩, hg0⟩
      · rintro ⟨⟨hdb, hdc⟩, _⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdb (by omega)
        have hdM : d ≤ M := (Nat.le_of_dvd (by omega) hdb).trans hbM
        exact ⟨⟨hd0, hdM⟩, hdb, hdc⟩
    rw [← Finset.sum_filter, hfilt, sum_moebius_divisors]
  rw [Finset.sum_congr rfl hmoeb_U, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hsum_d :
      (∑ t ∈ U, if d ∣ t.2.1 ∧ d ∣ t.2.2 then (μ d : ℤ) else 0) =
      (μ d : ℤ) * ((U.filter fun t => d ∣ t.2.1 ∧ d ∣ t.2.2).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_d]
  congr 1
  set V0 : Finset (ℕ × ℕ × ℕ) :=
    (boxA M).filter fun t =>
      t.1 < t.2.2 ∧ 2 * t.2.1 ≤ t.1 ∧ t.1 * t.2.2 ≤ M + t.2.1 ^ 2 ∧
      d ∣ t.2.1 ∧ d ∣ t.2.2
  set V2 : Finset (ℕ × ℕ × ℕ) :=
    V0.filter fun t => 2 ∣ t.1 ∧ 2 ∣ t.2.2
  have hU_filt : U.filter (fun t => d ∣ t.2.1 ∧ d ∣ t.2.2) =
      V0.filter (fun t => ¬ (2 ∣ t.1 ∧ 2 ∣ t.2.2)) := by
    ext t
    simp only [U, V0, Finset.mem_filter]
    tauto
  have hsplit : (V0.filter fun t => ¬ (2 ∣ t.1 ∧ 2 ∣ t.2.2)).card + V2.card = V0.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      simp only [V2, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro t h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hV0_card : V0.card = T0 M d := by
    unfold T0 L
    symm
    refine Finset.card_bij (fun t _ => (t.1, d * t.2.1, d * t.2.2)) ?_ ?_ ?_
    · rintro ⟨a1, b1, c1⟩ ht
      obtain ⟨ha, hb, hc, h1, h2, h3⟩ := (mem_LSet (by omega) hd1 hd1).mp ht
      simp only [one_mul] at h1 h2 h3
      obtain ⟨_, haM, hbM, hcM⟩ :=
        triple_bounds_nat ha h1 (Nat.mul_pos hd1 hb) (by linarith) h3
      simp only [V0, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, haM⟩, ⟨by nlinarith, hbM⟩, ⟨by nlinarith, hcM⟩⟩,
        h1, by linarith, h3, dvd_mul_right d b1, dvd_mul_right d c1⟩
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext (Nat.eq_of_mul_eq_mul_left hd1 heq.2.1)
        (Nat.eq_of_mul_eq_mul_left hd1 heq.2.2))
    · rintro ⟨a, b, c⟩ ht
      simp only [V0, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, _⟩⟩, h1, h2, h3, ⟨b1, rfl⟩, ⟨c1, rfl⟩⟩
      have hb1_pos : 0 < b1 := by nlinarith
      have hc1_pos : 0 < c1 := by nlinarith
      refine ⟨(a, b1, c1), (mem_LSet (by omega) hd1 hd1).mpr ?_, rfl⟩
      simp only [one_mul]
      exact ⟨by omega, hb1_pos, hc1_pos, h1, by linarith, h3⟩
  have hV2_card : V2.card = T2 M d := by
    unfold T2 L
    by_cases h2d : 2 ∣ d
    · rw [if_pos h2d]
      symm
      refine Finset.card_bij (fun t _ => (2 * t.1, d * t.2.1, d * t.2.2)) ?_ ?_ ?_
      · rintro ⟨a1, b1, c1⟩ ht
        obtain ⟨ha, hb, hc, h1, h2, h3⟩ := (mem_LSet (by omega) hd1 hd1).mp ht
        obtain ⟨_, haM, hbM, hcM⟩ :=
          triple_bounds_nat (by omega : 0 < 2 * a1) h1 (Nat.mul_pos hd1 hb) (by linarith) h3
        simp only [V2, V0, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, haM⟩, ⟨by nlinarith, hbM⟩, ⟨by nlinarith, hcM⟩⟩,
          h1, by linarith, h3, dvd_mul_right d b1, dvd_mul_right d c1⟩,
          dvd_mul_right 2 a1, dvd_mul_of_dvd_left h2d c1⟩
      · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext (Nat.eq_of_mul_eq_mul_left hd1 heq.2.1)
          (Nat.eq_of_mul_eq_mul_left hd1 heq.2.2))
      · rintro ⟨a, b, c⟩ ht
        simp only [V2, V0, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        rcases ht with ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, _⟩⟩, h1, h2, h3, ⟨b1, rfl⟩, ⟨c1, rfl⟩⟩,
          ⟨a1, rfl⟩, _⟩
        refine ⟨(a1, b1, c1), (mem_LSet (by omega) hd1 hd1).mpr ?_, rfl⟩
        exact ⟨by omega, by nlinarith, by nlinarith, h1, by linarith, h3⟩
    · rw [if_neg h2d]
      symm
      refine Finset.card_bij (fun t _ => (2 * t.1, d * t.2.1, 2 * d * t.2.2)) ?_ ?_ ?_
      · rintro ⟨a1, b1, c1⟩ ht
        obtain ⟨ha, hb, hc, h1, h2, h3⟩ := (mem_LSet (by omega) hd1 (by omega)).mp ht
        obtain ⟨_, haM, hbM, hcM⟩ :=
          triple_bounds_nat (by omega : 0 < 2 * a1) h1 (Nat.mul_pos hd1 hb) (by linarith) h3
        simp only [V2, V0, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, haM⟩, ⟨by nlinarith, hbM⟩, ⟨by nlinarith, hcM⟩⟩,
          h1, by linarith, h3, dvd_mul_right d b1, ⟨2 * c1, by ring⟩⟩,
          dvd_mul_right 2 a1, ⟨d * c1, by ring⟩⟩
      · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext (Nat.eq_of_mul_eq_mul_left hd1 heq.2.1)
          (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * d) heq.2.2))
      · rintro ⟨a, b, c⟩ ht
        simp only [V2, V0, boxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        rcases ht with ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, _⟩⟩, h1, h2, h3, ⟨b1, rfl⟩, ⟨c0, rfl⟩⟩,
          ⟨a1, rfl⟩, h2dc0⟩
        have h2c0 : 2 ∣ c0 := by
          rcases Nat.prime_two.dvd_mul.mp h2dc0 with h | h
          · exact absurd h h2d
          · exact h
        rcases h2c0 with ⟨c1, rfl⟩
        have hmul : d * (2 * c1) = 2 * d * c1 := by ring
        refine ⟨(a1, b1, c1), (mem_LSet (by omega) hd1 (by omega)).mpr ?_, ?_⟩
        · rw [hmul] at h1 h3
          exact ⟨by omega, by nlinarith, by nlinarith, h1, by linarith, h3⟩
        · simp [hmul]
  rw [hU_filt]
  omega

lemma T2_le_T0 (M d : ℕ) (hd : 1 ≤ d) : T2 M d ≤ T0 M d := by
  unfold T2 T0 L
  by_cases h2d : 2 ∣ d
  · rw [if_pos h2d]
    refine Finset.card_le_card_of_injOn (fun t => (2 * t.1, t.2.1, t.2.2)) ?_ ?_
    · rintro ⟨a1, b1, c1⟩ ht
      obtain ⟨ha, hb, hc, h1, h2, h3⟩ := (mem_LSet (by omega) hd hd).mp ht
      exact (mem_LSet (by omega) hd hd).mpr (by
        simp only [one_mul]
        exact ⟨by omega, hb, hc, h1, h2, h3⟩)
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (Prod.ext heq.2.1 heq.2.2)
  · rw [if_neg h2d]
    refine Finset.card_le_card_of_injOn (fun t => (2 * t.1, t.2.1, 2 * t.2.2)) ?_ ?_
    · rintro ⟨a1, b1, c1⟩ ht
      obtain ⟨ha, hb, hc, h1, h2, h3⟩ := (mem_LSet (by omega) hd (by omega)).mp ht
      refine (mem_LSet (by omega) hd hd).mpr ?_
      have hr : d * (2 * c1) = 2 * d * c1 := by ring
      simp only [one_mul, hr]
      exact ⟨by omega, hb, by omega, h1, h2, h3⟩
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢
      rcases heq with ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, by omega⟩

/-! Part 3: Double-sum representation of `L M p q r` -/

lemma L_eq_double_sum {M p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    L M p q r =
      ∑ a1 ∈ Finset.Icc 1 (2 * M), ∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
          (M + (q * b1) ^ 2) / (p * a1 * r) - (p * a1) / r
        else 0 := by
  unfold L LSet LBox
  rw [Finset.card_filter]
  simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a1 ha1 => ?_
  refine Finset.sum_congr rfl fun b1 hb1 => ?_
  have ha1_pos : 0 < a1 := (Finset.mem_Icc.mp ha1).1
  have hb1_le : b1 ≤ M := (Finset.mem_Icc.mp hb1).2
  have hpar_pos : 0 < p * a1 * r := Nat.mul_pos (Nat.mul_pos hp ha1_pos) hr
  have hr_pos : 0 < r := hr
  set lo := (p * a1) / r + 1
  set hi := (M + (q * b1) ^ 2) / (p * a1 * r)
  by_cases hcond : 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2
  · rw [if_pos hcond]
    have hhi_le : hi ≤ M + M ^ 2 := by
      have hqb_le : q * b1 ≤ M := by
        have hba : 2 * (q * b1) ≤ p * a1 := by linarith [hcond.1]
        have h4 : 4 * (q * b1) ^ 2 ≤ (p * a1) ^ 2 := by
          calc 4 * (q * b1) ^ 2 = (2 * (q * b1)) * (2 * (q * b1)) := by ring
            _ ≤ (p * a1) * (p * a1) := Nat.mul_le_mul hba hba
            _ = (p * a1) ^ 2 := by ring
        have h3 : 3 * (p * a1) ^ 2 ≤ 4 * M := by nlinarith [hcond.2]
        nlinarith
      have hnum : M + (q * b1) ^ 2 ≤ M + M ^ 2 :=
        Nat.add_le_add_left (Nat.pow_le_pow_left hqb_le 2) M
      exact (Nat.div_le_self _ _).trans hnum
    have hfilt :
        ((Finset.Icc 1 (M + M ^ 2)).filter fun c1 =>
          p * a1 < r * c1 ∧ 2 * q * b1 ≤ p * a1 ∧
          (p * a1) * (r * c1) ≤ M + (q * b1) ^ 2) =
        Finset.Icc lo hi := by
      ext c1
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, h1, _, h3⟩
        refine ⟨?_, ?_⟩
        · have : (p * a1) / r < c1 := (Nat.div_lt_iff_lt_mul hr_pos).mpr (by linarith)
          dsimp [lo]; omega
        · exact (Nat.le_div_iff_mul_le hpar_pos).mpr (by nlinarith)
      · rintro ⟨h1, h2⟩
        have hc1_pos : 1 ≤ c1 := (Nat.succ_le_succ (Nat.zero_le ((p * a1) / r))).trans h1
        refine ⟨⟨hc1_pos, h2.trans hhi_le⟩, ?_, hcond.1, ?_⟩
        · have hlt : (p * a1) / r < c1 := by dsimp [lo] at h1; omega
          have := (Nat.div_lt_iff_lt_mul hr_pos).mp hlt
          linarith
        · have := (Nat.le_div_iff_mul_le hpar_pos).mp h2
          nlinarith
    rw [← Finset.card_filter, hfilt, Nat.card_Icc]
    dsimp [lo, hi]
    omega
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun c1 _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hcond
    refine ⟨h2, ?_⟩
    have : (p * a1) ^ 2 < (p * a1) * (r * c1) := by nlinarith
    omega

lemma div_le_div_of_sq_le {M p q r a1 b1 : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (ha1 : 1 ≤ a1)
    (hsq : (p * a1) ^ 2 ≤ M + (q * b1) ^ 2) :
    (p * a1) / r ≤ (M + (q * b1) ^ 2) / (p * a1 * r) := by
  have hpar_pos : 0 < p * a1 * r := Nat.mul_pos (Nat.mul_pos hp ha1) hr
  rw [Nat.le_div_iff_mul_le hpar_pos]
  have h1 : (p * a1) / r * r ≤ p * a1 := Nat.div_mul_le_self (p * a1) r
  calc
    (p * a1) / r * (p * a1 * r) = ((p * a1) / r * r) * (p * a1) := by ring
    _ ≤ (p * a1) * (p * a1) := Nat.mul_le_mul_right _ h1
    _ = (p * a1) ^ 2 := by ring
    _ ≤ M + (q * b1) ^ 2 := hsq

lemma nat_div_sub_real_approx {u v : ℕ} (hv : 0 < v) :
    ((u : ℝ) / (v : ℝ)) - 1 < ((u / v : ℕ) : ℝ) ∧ ((u / v : ℕ) : ℝ) ≤ (u : ℝ) / (v : ℝ) := by
  have hvr : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hvr]
    have h1 : u < (u / v + 1) * v := by
      have := Nat.lt_div_mul_add (a := u) hv
      linarith
    exact_mod_cast h1
  · rw [le_div_iff₀ hvr]
    exact_mod_cast Nat.div_mul_le_self u v

lemma abs_floor_diff_approx {M p q r a1 b1 : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (ha1 : 1 ≤ a1)
    (hsq : (p * a1) ^ 2 ≤ M + (q * b1) ^ 2) :
    |(((M + (q * b1) ^ 2) / (p * a1 * r) - (p * a1) / r : ℕ) : ℝ) -
      (((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - ((p * a1 : ℕ) : ℝ) ^ 2) /
        ((p * a1 * r : ℕ) : ℝ))| ≤ 1 := by
  have hle := div_le_div_of_sq_le hp hr ha1 hsq
  rw [Nat.cast_sub hle]
  have hpar_pos : 0 < p * a1 * r := Nat.mul_pos (Nat.mul_pos hp ha1) hr
  have h1 := nat_div_sub_real_approx (u := M + (q * b1) ^ 2) (v := p * a1 * r) hpar_pos
  have h2 := nat_div_sub_real_approx (u := p * a1) (v := r) hr
  have ha_ne : ((p * a1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hsub_eq :
      (((M + (q * b1) ^ 2 : ℕ) : ℝ) / ((p * a1 * r : ℕ) : ℝ)) -
        ((p * a1 : ℕ) : ℝ) / (r : ℝ) =
      ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - ((p * a1 : ℕ) : ℝ) ^ 2) /
        ((p * a1 * r : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [← hsub_eq]
  rw [abs_le]
  constructor <;> linarith

/-! Part 4: Uniform tail bound for `L M 1 d d` -/

lemma L_one_d_d_zero_of_gt_sqrt {M d : ℕ} (hd : Nat.sqrt M < d) : L M 1 d d = 0 := by
  have hd1 : 1 ≤ d := by omega
  unfold L
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a1, b1, c1⟩ ht
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := (mem_LSet (by omega) hd1 hd1).mp ht
  simp only [one_mul] at h1 h2 h3
  obtain ⟨h3a, _, _, _⟩ := triple_bounds_nat ha h1 (Nat.mul_pos hd1 hb) (by linarith) h3
  have hd2a : 2 * d ≤ a1 := by nlinarith
  have hd2M : d ^ 2 ≤ M := by nlinarith
  have := (Nat.le_sqrt).mpr (by simpa [sq] using hd2M)
  omega

lemma L_one_d_d_le {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    (L M 1 d d : ℝ) ≤
      (M : ℝ) * Real.sqrt M / (d : ℝ) ^ 2 + 2 * (M : ℝ) / (d : ℝ) := by
  rw [L_eq_double_sum (by omega) hd hd]
  push_cast
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  set K := Nat.sqrt (4 * M)
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt M := by
    have h1 : (K : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le (4 * M)
    have h2 : (K : ℝ) ^ 2 ≤ (2 * Real.sqrt M) ^ 2 := by
      calc (K : ℝ) ^ 2 ≤ 4 * (M : ℝ) := h1
        _ = (2 * Real.sqrt M) ^ 2 := by rw [mul_pow, Real.sq_sqrt hMr.le]; ring
    nlinarith [show (0 : ℝ) ≤ K by positivity]
  have hzero_a : ∀ a1 ∈ Finset.Icc 1 (2 * M), K < a1 →
      (∑ b1 ∈ Finset.Icc 1 M,
        if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
          (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
        else 0) = 0 := by
    intro a1 _ ha1
    refine Finset.sum_eq_zero fun b1 _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have h1' : 2 * (d * b1) ≤ a1 := by linarith
    have h4 : 4 * (d * b1) ^ 2 ≤ a1 ^ 2 := by
      calc 4 * (d * b1) ^ 2 = (2 * (d * b1)) * (2 * (d * b1)) := by ring
        _ ≤ a1 * a1 := Nat.mul_le_mul h1' h1'
        _ = a1 ^ 2 := by ring
    have h3 : 3 * a1 ^ 2 ≤ 4 * M := by nlinarith
    have hsq : a1 ^ 2 ≤ 4 * M := by omega
    have := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
    omega
  have hsub_a : Finset.Icc 1 K ⊆ Finset.Icc 1 (2 * M) := by
    intro a1 ha1
    rcases Finset.mem_Icc.mp ha1 with ⟨h1, h2⟩
    refine Finset.mem_Icc.mpr ⟨h1, h2.trans ?_⟩
    have : K * K ≤ 4 * M := Nat.sqrt_le (4 * M)
    nlinarith
  have hsum_cut :
      (∑ a1 ∈ Finset.Icc 1 (2 * M), ∑ b1 ∈ Finset.Icc 1 M,
        if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
          (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
        else 0) =
      ∑ a1 ∈ Finset.Icc 1 K, ∑ b1 ∈ Finset.Icc 1 M,
        if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
          (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
        else 0 := by
    symm
    refine Finset.sum_subset hsub_a fun a1 ha1 hnot => ?_
    have h1 : 1 ≤ a1 := (Finset.mem_Icc.mp ha1).1
    have hgt : K < a1 := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    exact hzero_a a1 ha1 hgt
  rw [hsum_cut]
  have hinner : ∀ a1 ∈ Finset.Icc 1 K,
      (∑ b1 ∈ Finset.Icc 1 M,
        if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
          (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
        else 0) ≤
      (M : ℝ) / (2 * (d : ℝ) ^ 2) + (Real.sqrt M) / (d : ℝ) := by
    intro a1 ha1
    rcases Finset.mem_Icc.mp ha1 with ⟨ha1_pos, ha1_K⟩
    have ha1_r : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast ha1_pos
    have ha1_le : (a1 : ℝ) ≤ 2 * Real.sqrt M :=
      (by exact_mod_cast ha1_K : (a1 : ℝ) ≤ K).trans hK_le
    set B := a1 / (2 * d)
    have hB_le_M : B ≤ M := by
      have hK2M : K ≤ 2 * M := by
        have := Nat.sqrt_le (4 * M)
        nlinarith
      have h2dB : 2 * d * B ≤ a1 := by simpa [B, mul_comm] using Nat.div_mul_le_self a1 (2 * d)
      have h2B : 2 * B ≤ a1 := (Nat.mul_le_mul_right B (by omega : 2 ≤ 2 * d)).trans h2dB
      omega
    have hterm_le : ∀ b1 ∈ Finset.Icc 1 M,
        (if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
          (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
        else 0) ≤
        if b1 ≤ B then (M : ℝ) / ((a1 : ℝ) * (d : ℝ)) + 1 else 0 := by
      intro b1 _
      by_cases hc : 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2
      · have hb1B : b1 ≤ B := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr (by linarith [hc.1])
        rw [if_pos hc, if_pos hb1B]
        have happ := abs_floor_diff_approx (M := M) (p := 1) (q := d) (r := d)
          (a1 := a1) (b1 := b1) (by omega) hd ha1_pos hc.2
        have hup := (abs_le.mp happ).2
        have hdb_le_a : ((d * b1 : ℕ) : ℝ) ^ 2 ≤ ((1 * a1 : ℕ) : ℝ) ^ 2 := by
          have : d * b1 ≤ a1 := by linarith [hc.1]
          exact_mod_cast Nat.pow_le_pow_left (by simpa using this) 2
        have hfrac :
            ((M : ℝ) + ((d * b1 : ℕ) : ℝ) ^ 2 - ((1 * a1 : ℕ) : ℝ) ^ 2) /
              ((1 * a1 * d : ℕ) : ℝ) ≤ (M : ℝ) / ((a1 : ℝ) * (d : ℝ)) := by
          have hden : ((1 * a1 * d : ℕ) : ℝ) = (a1 : ℝ) * (d : ℝ) := by push_cast; ring
          rw [hden]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · rw [if_neg hc]
        split_ifs <;> positivity
    calc
      (∑ b1 ∈ Finset.Icc 1 M,
          if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
            (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
          else 0)
        ≤ ∑ b1 ∈ Finset.Icc 1 M, (if b1 ≤ B then (M : ℝ) / ((a1 : ℝ) * (d : ℝ)) + 1 else 0) :=
          Finset.sum_le_sum hterm_le
      _ = (B : ℝ) * ((M : ℝ) / ((a1 : ℝ) * (d : ℝ)) + 1) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.Icc 1 M).filter (· ≤ B) = Finset.Icc 1 B := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hfilt, Nat.card_Icc]
          simp
      _ ≤ ((a1 : ℝ) / (2 * (d : ℝ))) * ((M : ℝ) / ((a1 : ℝ) * (d : ℝ)) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := (nat_div_sub_real_approx (u := a1) (v := 2 * d) (by omega)).2
          simpa [Nat.cast_mul] using this
      _ = (M : ℝ) / (2 * (d : ℝ) ^ 2) + (a1 : ℝ) / (2 * (d : ℝ)) := by
          field_simp
      _ ≤ (M : ℝ) / (2 * (d : ℝ) ^ 2) + Real.sqrt M / (d : ℝ) := by
          have : (a1 : ℝ) / (2 * (d : ℝ)) ≤ Real.sqrt M / (d : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hdr]
            nlinarith
          linarith
  calc
    (∑ a1 ∈ Finset.Icc 1 K, ∑ b1 ∈ Finset.Icc 1 M,
        if 2 * d * b1 ≤ 1 * a1 ∧ (1 * a1) ^ 2 ≤ M + (d * b1) ^ 2 then
          (((M + (d * b1) ^ 2) / (1 * a1 * d) - (1 * a1) / d : ℕ) : ℝ)
        else 0)
      ≤ ∑ _a1 ∈ Finset.Icc 1 K, ((M : ℝ) / (2 * (d : ℝ) ^ 2) + Real.sqrt M / (d : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (K : ℝ) * ((M : ℝ) / (2 * (d : ℝ) ^ 2) + Real.sqrt M / (d : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ (2 * Real.sqrt M) * ((M : ℝ) / (2 * (d : ℝ) ^ 2) + Real.sqrt M / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = (M : ℝ) * Real.sqrt M / (d : ℝ) ^ 2 + 2 * (M : ℝ) / (d : ℝ) := by
        have hsq : Real.sqrt M * Real.sqrt M = (M : ℝ) := Real.mul_self_sqrt hMr.le
        field_simp
        nlinarith

lemma sum_inv_sq_Icc_le (D K : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
  by_cases hDK : D + 1 ≤ K
  · have hstep : ∀ d ∈ Finset.Icc (D + 1) K,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have heq : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) =
          1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
        field_simp [hd_pos.ne', hd1_pos.ne']
        linarith [hd_cast]
      rw [heq]
      exact one_div_le_one_div_of_le (mul_pos hd1_pos hd_pos) (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith [hd_cast]) hd_pos.le)
    have htele : ∀ n : ℕ,
        ∑ d ∈ Finset.Icc (D + 1) (D + n), (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
        1 / (D : ℝ) - 1 / ((D + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc (D + 1) (D + (n + 1)) =
            insert (D + n + 1) (Finset.Icc (D + 1) (D + n)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hsub : D + n + 1 - 1 = D + n := by omega
        rw [hsub]
        have hadd : D + (n + 1) = D + n + 1 := by omega
        rw [hadd]
        ring
    calc
      ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Icc (D + 1) K, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (D : ℝ) - 1 / (K : ℝ) := by
          have := htele (K - D)
          rwa [Nat.add_sub_of_le (by omega : D ≤ K)] at this
      _ ≤ 1 / (D : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc (D + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

lemma sum_inv_Icc_le_two_sqrt (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) := by
      have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hs1 : 0 < Real.sqrt (K + 1 : ℕ) := Real.sqrt_pos.mpr hK1
      have hs0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
      have hsum_pos : 0 < Real.sqrt (K + 1 : ℕ) + Real.sqrt K := by linarith
      have hdiff : (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) *
          (Real.sqrt (K + 1 : ℕ) + Real.sqrt K) = 1 := by
        have hsq1 : Real.sqrt (K + 1 : ℕ) ^ 2 = ((K + 1 : ℕ) : ℝ) := Real.sq_sqrt hK1.le
        have hsq0 : Real.sqrt K ^ 2 = (K : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at hsq1 ⊢
        nlinarith
      have hle_sum : Real.sqrt (K + 1 : ℕ) + Real.sqrt K ≤ 2 * ((K + 1 : ℕ) : ℝ) := by
        have h1 : Real.sqrt (K + 1 : ℕ) ≤ ((K + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
          nlinarith [Real.sq_sqrt hK1.le, hs1]
        have h2 : Real.sqrt K ≤ Real.sqrt (K + 1 : ℕ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K)
        linarith
      have hmul : 1 ≤ 2 * (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) * ((K + 1 : ℕ) : ℝ) := by
        have hnonneg : 0 ≤ Real.sqrt (K + 1 : ℕ) - Real.sqrt K :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K))
        nlinarith
      rw [div_le_iff₀ hK1]
      linarith
    linarith

lemma tail_bound {M D : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc (D + 1) M, (L M 1 d d : ℝ)) / ((M : ℝ) * Real.sqrt M) ≤
      1 / (D : ℝ) + 4 / Real.sqrt (Real.sqrt M) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hden : 0 < (M : ℝ) * Real.sqrt M := mul_pos hMr hsqM
  set K := Nat.sqrt M
  have hKM : K ≤ M := Nat.sqrt_le_self M
  have hcut :
      ∑ d ∈ Finset.Icc (D + 1) M, (L M 1 d d : ℝ) =
      ∑ d ∈ Finset.Icc (D + 1) K, (L M 1 d d : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hKM) fun d hd hnot => ?_
    have hgt : K < d := by
      rcases Finset.mem_Icc.mp hd with ⟨h1, _⟩
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    simp [L_one_d_d_zero_of_gt_sqrt hgt]
  rw [hcut]
  have hsum_le :
      ∑ d ∈ Finset.Icc (D + 1) K, (L M 1 d d : ℝ) ≤
      (M : ℝ) * Real.sqrt M * (∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ^ 2) +
      2 * (M : ℝ) * (∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hL := L_one_d_d_le hM hd1
    rw [mul_one_div, mul_one_div]
    exact hL
  have h1 : ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (D : ℝ) :=
    sum_inv_sq_Icc_le D K hD
  have h2 : ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt K := by
    calc
      ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
            (fun _ _ _ => by positivity)
      _ ≤ 2 * Real.sqrt K := sum_inv_Icc_le_two_sqrt K
  have hK_le_sq : (K : ℝ) ≤ Real.sqrt M := by
    have : (K : ℝ) ^ 2 ≤ (M : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le M
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ K)]
    exact Real.sqrt_le_sqrt this
  have hsqK_le : Real.sqrt K ≤ Real.sqrt (Real.sqrt M) := Real.sqrt_le_sqrt hK_le_sq
  have htot :
      ∑ d ∈ Finset.Icc (D + 1) K, (L M 1 d d : ℝ) ≤
      (M : ℝ) * Real.sqrt M * (1 / (D : ℝ)) +
      4 * (M : ℝ) * Real.sqrt (Real.sqrt M) := by
    have hA : (M : ℝ) * Real.sqrt M * (∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ^ 2) ≤
        (M : ℝ) * Real.sqrt M * (1 / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hden.le
    have hB : 2 * (M : ℝ) * (∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ)) ≤
        4 * (M : ℝ) * Real.sqrt (Real.sqrt M) := by
      have : ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt (Real.sqrt M) :=
        h2.trans (by linarith)
      nlinarith
    linarith
  rw [div_le_iff₀ hden]
  have hsqsq : Real.sqrt (Real.sqrt M) * Real.sqrt (Real.sqrt M) = Real.sqrt M :=
    Real.mul_self_sqrt hsqM.le
  have hss_ne : Real.sqrt (Real.sqrt M) ≠ 0 := (Real.sqrt_pos.mpr hsqM).ne'
  have hrhs :
      (1 / (D : ℝ) + 4 / Real.sqrt (Real.sqrt M)) * ((M : ℝ) * Real.sqrt M) =
      (M : ℝ) * Real.sqrt M * (1 / (D : ℝ)) + 4 * (M : ℝ) * Real.sqrt (Real.sqrt M) := by
    field_simp [hss_ne]
    nlinarith [hsqsq]
  linarith

/-! Part 5: 1D profile `g`, antiderivative `G`, and fixed-`(p, q, r)` limit -/

noncomputable def g (α : ℝ) : ℝ :=
  if α ≤ 1 then 1 / 2 - 11 / 24 * α ^ 2
  else if α ≤ 2 / Real.sqrt 3 then
    1 / 2 - 11 / 24 * α ^ 2 + 2 / 3 * ((α ^ 2 - 1) * Real.sqrt (α ^ 2 - 1) / α)
  else 0

noncomputable def G (α : ℝ) : ℝ :=
  if α ≤ 1 then α / 2 - 11 / 72 * α ^ 3
  else if α ≤ 2 / Real.sqrt 3 then
    α / 2 - 11 / 72 * α ^ 3 +
      2 / 3 * ((α ^ 2 - 1) * Real.sqrt (α ^ 2 - 1) / 3 - Real.sqrt (α ^ 2 - 1) +
        Real.arctan (Real.sqrt (α ^ 2 - 1)))
  else Real.pi / 9

noncomputable def gMid (α : ℝ) : ℝ :=
  1 / 2 - 11 / 24 * α ^ 2 + 2 / 3 * ((α ^ 2 - 1) * Real.sqrt (α ^ 2 - 1) / α)

noncomputable def GMid (α : ℝ) : ℝ :=
  α / 2 - 11 / 72 * α ^ 3 +
    2 / 3 * ((α ^ 2 - 1) * Real.sqrt (α ^ 2 - 1) / 3 - Real.sqrt (α ^ 2 - 1) +
      Real.arctan (Real.sqrt (α ^ 2 - 1)))

lemma one_lt_two_div_sqrt_three : (1 : ℝ) < 2 / Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ h3, one_mul]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma arctan_inv_sqrt_three : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
  rw [← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma gMid_at_one : gMid 1 = 1 / 2 - 11 / 24 * 1 ^ 2 := by
  simp [gMid]

lemma gMid_at_end : gMid (2 / Real.sqrt 3) = 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (2 / Real.sqrt 3) ^ 2 - 1 = 1 / 3 := by
    field_simp [h3.ne']
    linarith
  have h2 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  unfold gMid
  rw [h1, h2]
  have h4 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    field_simp [h3.ne']
    linarith
  rw [h4]
  field_simp [h3.ne']
  ring

lemma GMid_at_one : GMid 1 = 1 / 2 - 11 / 72 * 1 ^ 3 := by
  simp [GMid]

lemma GMid_at_end : GMid (2 / Real.sqrt 3) = Real.pi / 9 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (2 / Real.sqrt 3) ^ 2 - 1 = 1 / 3 := by
    field_simp [h3.ne']
    linarith
  have h2 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  unfold GMid
  rw [h1, h2, arctan_inv_sqrt_three]
  field_simp [h3.ne']
  nlinarith [hsq]

lemma g_eq_gMid {α : ℝ} (h1 : 1 ≤ α) (h2 : α ≤ 2 / Real.sqrt 3) : g α = gMid α := by
  unfold g
  split_ifs with hle1
  · have : α = 1 := le_antisymm hle1 h1
    subst this
    exact gMid_at_one.symm
  · rfl

lemma G_eq_GMid {α : ℝ} (h1 : 1 ≤ α) (h2 : α ≤ 2 / Real.sqrt 3) : G α = GMid α := by
  unfold G
  split_ifs with hle1
  · have : α = 1 := le_antisymm hle1 h1
    subst this
    exact GMid_at_one.symm
  · rfl

lemma hasDerivAt_GMid {α : ℝ} (hα : 1 < α) : HasDerivAt GMid (gMid α) α := by
  have hα0 : 0 < α := by linarith
  have hpos : 0 < α ^ 2 - 1 := by nlinarith
  set u := Real.sqrt (α ^ 2 - 1)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hpos
  have hu_sq : u ^ 2 = α ^ 2 - 1 := Real.sq_sqrt hpos.le
  have h_sub : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * α) α := by
    simpa using (hasDerivAt_pow 2 α).sub_const 1
  have h_u : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1)) (α / u) α := by
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp α h_sub).congr_deriv ?_
    change 1 / (2 * u) * (2 * α) = α / u
    field_simp [hu_pos.ne']
  have h_f : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t + Real.arctan t)
      (u ^ 2 - 1 + 1 / (1 + u ^ 2)) u := by
    have hf1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
      refine ((hasDerivAt_pow 3 u).div_const 3).congr_deriv ?_
      norm_num
    have hf2 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have hf3 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
    exact (hf1.sub hf2).add hf3
  have h_comp : HasDerivAt
      (fun x : ℝ => Real.sqrt (x ^ 2 - 1) ^ 3 / 3 - Real.sqrt (x ^ 2 - 1) +
        Real.arctan (Real.sqrt (x ^ 2 - 1)))
      ((u ^ 2 - 1 + 1 / (1 + u ^ 2)) * (α / u)) α := by
    simpa [Function.comp_def] using h_f.comp α h_u
  have h_eq : ∀ᶠ x in 𝓝 α,
      GMid x = x / 2 - 11 / 72 * x ^ 3 +
        2 / 3 * (Real.sqrt (x ^ 2 - 1) ^ 3 / 3 - Real.sqrt (x ^ 2 - 1) +
          Real.arctan (Real.sqrt (x ^ 2 - 1))) := by
    filter_upwards [eventually_gt_nhds hα] with x hx
    have hxp : 0 ≤ x ^ 2 - 1 := by nlinarith
    unfold GMid
    have hcub : Real.sqrt (x ^ 2 - 1) ^ 3 = (x ^ 2 - 1) * Real.sqrt (x ^ 2 - 1) := by
      rw [pow_succ, Real.sq_sqrt hxp]
    rw [hcub]
  have h_poly : HasDerivAt (fun x : ℝ => x / 2 - 11 / 72 * x ^ 3)
      (1 / 2 - 11 / 24 * α ^ 2) α := by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) α := by
      simpa using (hasDerivAt_id α).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 11 / 72 * x ^ 3) (11 / 24 * α ^ 2) α := by
      refine ((hasDerivAt_pow 3 α).const_mul (11 / 72 : ℝ)).congr_deriv ?_
      norm_num; ring
    exact h1.sub h2
  have h_tot := h_poly.add (h_comp.const_mul (2 / 3 : ℝ))
  refine (h_tot.congr_of_eventuallyEq h_eq).congr_deriv ?_
  unfold gMid
  have h1u : 1 + u ^ 2 = α ^ 2 := by linarith
  rw [h1u]
  field_simp [hα0.ne', hu_pos.ne']
  nlinarith [hu_sq]

lemma hasDerivAt_gMid {α : ℝ} (hα : 1 < α) :
    HasDerivAt gMid
      (-(11 / 12) * α + 2 / 3 * (Real.sqrt (α ^ 2 - 1) * (2 * α ^ 2 + 1) / α ^ 2)) α := by
  have hα0 : 0 < α := by linarith
  have hpos : 0 < α ^ 2 - 1 := by nlinarith
  set u := Real.sqrt (α ^ 2 - 1)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hpos
  have hu_sq : u ^ 2 = α ^ 2 - 1 := Real.sq_sqrt hpos.le
  have h_sub : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * α) α := by
    simpa using (hasDerivAt_pow 2 α).sub_const 1
  have h_u : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1)) (α / u) α := by
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp α h_sub).congr_deriv ?_
    change 1 / (2 * u) * (2 * α) = α / u
    field_simp [hu_pos.ne']
  have h_num : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) * Real.sqrt (x ^ 2 - 1))
      (2 * α * u + (α ^ 2 - 1) * (α / u)) α :=
    h_sub.mul h_u
  have h_quot : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) * Real.sqrt (x ^ 2 - 1) / x)
      (((2 * α * u + (α ^ 2 - 1) * (α / u)) * α - (α ^ 2 - 1) * u * 1) / α ^ 2) α :=
    h_num.div (hasDerivAt_id α) hα0.ne'
  have h_poly : HasDerivAt (fun x : ℝ => 1 / 2 - 11 / 24 * x ^ 2) (-(11 / 12) * α) α := by
    have h1 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 α := hasDerivAt_const α _
    have h2 : HasDerivAt (fun x : ℝ => 11 / 24 * x ^ 2) (11 / 12 * α) α := by
      refine ((hasDerivAt_pow 2 α).const_mul (11 / 24 : ℝ)).congr_deriv ?_
      norm_num; ring
    refine (h1.sub h2).congr_deriv ?_
    ring
  refine (h_poly.add (h_quot.const_mul (2 / 3 : ℝ))).congr_deriv ?_
  field_simp [hα0.ne', hu_pos.ne']
  nlinarith [hu_sq]

lemma g_antitone : AntitoneOn g (Set.Ici 0) := by
  have hmid_cont : ContinuousOn gMid (Set.Icc 1 (2 / Real.sqrt 3)) := by
    unfold gMid
    refine ContinuousOn.add ?_ ?_
    · fun_prop
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.div ?_ continuousOn_id fun x hx => ?_
      · fun_prop
      · linarith [hx.1]
  have hmid_anti : AntitoneOn gMid (Set.Icc 1 (2 / Real.sqrt 3)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hmid_cont ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (hasDerivAt_gMid hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_gMid hx.1).deriv]
      have hx0 : 0 < x := by linarith [hx.1]
      have h3x : 3 * x ^ 2 ≤ 4 := by
        have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hle : x * Real.sqrt 3 ≤ 2 := (le_div_iff₀ h3).mp hx.2.le
        nlinarith [sq_nonneg (x * Real.sqrt 3 - 2)]
      set u := Real.sqrt (x ^ 2 - 1)
      have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
      have hu_sq : u ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith [hx.1])
      have hsq_le : (8 * u * (2 * x ^ 2 + 1)) ^ 2 ≤ (11 * x ^ 3) ^ 2 := by
        have h1 : (11 * x ^ 3) ^ 2 - (8 * u * (2 * x ^ 2 + 1)) ^ 2 =
            (4 - 3 * x ^ 2) * (45 * x ^ 4 + 60 * x ^ 2 + 16) := by
          have hu2 : (8 * u * (2 * x ^ 2 + 1)) ^ 2 = 64 * u ^ 2 * (2 * x ^ 2 + 1) ^ 2 := by ring
          rw [hu2, hu_sq]
          ring
        have h2 : 0 ≤ (4 - 3 * x ^ 2) * (45 * x ^ 4 + 60 * x ^ 2 + 16) := by
          refine mul_nonneg (by linarith) (by positivity)
        linarith
      have h8 : 8 * u * (2 * x ^ 2 + 1) ≤ 11 * x ^ 3 := by
        nlinarith [show (0 : ℝ) ≤ 8 * u * (2 * x ^ 2 + 1) by positivity,
          show (0 : ℝ) ≤ 11 * x ^ 3 by positivity]
      have hdiv : 2 / 3 * (u * (2 * x ^ 2 + 1) / x ^ 2) ≤ 11 / 12 * x := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < x ^ 2)]
        linarith
      linarith
  have h12 : (1 : ℝ) < 2 / Real.sqrt 3 := one_lt_two_div_sqrt_three
  have h01 : AntitoneOn g (Set.Icc 0 1) := by
    intro x hx y hy hxy
    simp only [g, hx.2, hy.2, ↓reduceIte]
    nlinarith [hx.1, hy.1]
  have h1e : AntitoneOn g (Set.Icc 1 (2 / Real.sqrt 3)) := by
    intro x hx y hy hxy
    rw [g_eq_gMid hx.1 hx.2, g_eq_gMid hy.1 hy.2]
    exact hmid_anti hx hy hxy
  have he_inf : AntitoneOn g (Set.Ici (2 / Real.sqrt 3)) := by
    intro x hx y hy _
    have gx : g x = 0 := by
      by_cases hx0 : x = 2 / Real.sqrt 3
      · subst hx0; rw [g_eq_gMid h12.le le_rfl, gMid_at_end]
      · have hgt : 2 / Real.sqrt 3 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        unfold g
        rw [if_neg (by linarith), if_neg (by linarith)]
    have gy : g y = 0 := by
      by_cases hy0 : y = 2 / Real.sqrt 3
      · subst hy0; rw [g_eq_gMid h12.le le_rfl, gMid_at_end]
      · have hgt : 2 / Real.sqrt 3 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        unfold g
        rw [if_neg (by linarith), if_neg (by linarith)]
    rw [gx, gy]
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  by_cases hx1 : x ≤ 1
  · by_cases hy1 : y ≤ 1
    · exact h01 ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
    · by_cases hye : y ≤ 2 / Real.sqrt 3
      · exact (h1e ⟨le_rfl, h12.le⟩ ⟨by linarith, hye⟩ (by linarith)).trans
          (h01 ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1)
      · exact (he_inf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)).trans
          ((h1e ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12.le).trans
            (h01 ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1))
  · by_cases hxe : x ≤ 2 / Real.sqrt 3
    · by_cases hye : y ≤ 2 / Real.sqrt 3
      · exact h1e ⟨by linarith, hxe⟩ ⟨by linarith, hye⟩ hxy
      · exact (he_inf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)).trans
          (h1e ⟨by linarith, hxe⟩ ⟨h12.le, le_rfl⟩ hxe)
    · exact he_inf (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hxy

lemma G_mvt_piece {a b u v : ℝ} (_hab : a ≤ b) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
    (hcont : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x)
    (ha0 : 0 ≤ a) :
    (v - u) * g v ≤ G v - G u ∧ G v - G u ≤ (v - u) * g u := by
  by_cases hlt : u < v
  · have hsub_cc : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hv
    have hsub_oo : Set.Ioo u v ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hu hv
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G g hlt
      (hcont.mono hsub_cc) (fun x hx => hderiv x (hsub_oo hx))
    have hvu : 0 < v - u := sub_pos.mpr hlt
    have hGeq : G v - G u = (v - u) * g c := by
      have := (eq_div_iff hvu.ne').mp hslope
      linarith
    have hc1 : g v ≤ g c :=
      g_antitone (Set.mem_Ici.mpr (by linarith [hc.1])) (Set.mem_Ici.mpr (by linarith [hc.2])) hc.2.le
    have hc2 : g c ≤ g u :=
      g_antitone (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith [hc.1])) hc.1.le
    rw [hGeq]
    exact ⟨mul_le_mul_of_nonneg_left hc1 hvu.le, mul_le_mul_of_nonneg_left hc2 hvu.le⟩
  · have heq : u = v := le_antisymm huv (not_lt.mp hlt)
    subst heq
    simp

lemma G_mvt_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * g v ≤ G v - G u ∧ G v - G u ≤ (v - u) * g u := by
  have h12 : (1 : ℝ) < 2 / Real.sqrt 3 := one_lt_two_div_sqrt_three
  have hc01 : ContinuousOn G (Set.Icc 0 1) := by
    have heq : Set.EqOn G (fun x => x / 2 - 11 / 72 * x ^ 3) (Set.Icc 0 1) := by
      intro x hx; simp [G, hx.2]
    exact (by fun_prop : ContinuousOn (fun x : ℝ => x / 2 - 11 / 72 * x ^ 3) _).congr heq
  have hd01 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (g x) x := by
    intro x hx
    have heq : ∀ᶠ y in 𝓝 x, G y = y / 2 - 11 / 72 * y ^ 3 := by
      filter_upwards [eventually_lt_nhds hx.2] with y hy
      simp [G, hy.le]
    have h1 : HasDerivAt (fun y : ℝ => y / 2 - 11 / 72 * y ^ 3) (1 / 2 - 11 / 24 * x ^ 2) x := by
      have ha : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id x).div_const 2
      have hb : HasDerivAt (fun y : ℝ => 11 / 72 * y ^ 3) (11 / 24 * x ^ 2) x := by
        refine ((hasDerivAt_pow 3 x).const_mul (11 / 72 : ℝ)).congr_deriv ?_
        norm_num; ring
      exact ha.sub hb
    have hgx : g x = 1 / 2 - 11 / 24 * x ^ 2 := by simp [g, hx.2.le]
    rw [hgx]
    exact h1.congr_of_eventuallyEq heq
  have hc1e : ContinuousOn G (Set.Icc 1 (2 / Real.sqrt 3)) := by
    have heq : Set.EqOn G GMid (Set.Icc 1 (2 / Real.sqrt 3)) := fun x hx => G_eq_GMid hx.1 hx.2
    refine ContinuousOn.congr ?_ heq
    unfold GMid
    fun_prop
  have hd1e : ∀ x ∈ Set.Ioo 1 (2 / Real.sqrt 3), HasDerivAt G (g x) x := by
    intro x hx
    have heq : ∀ᶠ y in 𝓝 x, G y = GMid y := by
      filter_upwards [eventually_gt_nhds hx.1, eventually_lt_nhds hx.2] with y hy1 hy2
      exact G_eq_GMid hy1.le hy2.le
    rw [g_eq_gMid hx.1.le hx.2.le]
    exact (hasDerivAt_GMid hx.1).congr_of_eventuallyEq heq
  have hce : ∀ b : ℝ, 2 / Real.sqrt 3 ≤ b → ContinuousOn G (Set.Icc (2 / Real.sqrt 3) b) := by
    intro b _
    have heq : Set.EqOn G (fun _ => Real.pi / 9) (Set.Icc (2 / Real.sqrt 3) b) := by
      intro x hx
      by_cases hxeq : x = 2 / Real.sqrt 3
      · subst hxeq; rw [G_eq_GMid h12.le le_rfl, GMid_at_end]
      · have hgt : 2 / Real.sqrt 3 < x := lt_of_le_of_ne hx.1 (Ne.symm hxeq)
        unfold G
        rw [if_neg (by linarith), if_neg (by linarith)]
    exact continuousOn_const.congr heq
  have hde : ∀ b : ℝ, ∀ x ∈ Set.Ioo (2 / Real.sqrt 3) b, HasDerivAt G (g x) x := by
    intro b x hx
    have heq : ∀ᶠ y in 𝓝 x, G y = Real.pi / 9 := by
      filter_upwards [eventually_gt_nhds hx.1] with y hy
      unfold G
      rw [if_neg (by linarith), if_neg (by linarith)]
    have hgx : g x = 0 := by
      unfold g
      rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1])]
    rw [hgx]
    exact (hasDerivAt_const x (Real.pi / 9)).congr_of_eventuallyEq heq
  have hglue : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ y → y ≤ z →
      ((y - x) * g y ≤ G y - G x ∧ G y - G x ≤ (y - x) * g x) →
      ((z - y) * g z ≤ G z - G y ∧ G z - G y ≤ (z - y) * g y) →
      (z - x) * g z ≤ G z - G x ∧ G z - G x ≤ (z - x) * g x := by
    intro x y z hx hxy hyz h1 h2
    have hgy_ge : g z ≤ g y :=
      g_antitone (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hyz
    have hgy_le : g y ≤ g x :=
      g_antitone (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith)) hxy
    constructor
    · nlinarith [h1.1, h2.1, sub_nonneg.mpr hxy, sub_nonneg.mpr hyz]
    · nlinarith [h1.2, h2.2, sub_nonneg.mpr hxy, sub_nonneg.mpr hyz]
  by_cases hu1 : u ≤ 1
  · by_cases hv1 : v ≤ 1
    · exact G_mvt_piece (by norm_num) hu huv hv1 hc01 hd01 le_rfl
    · have hp1 := G_mvt_piece (by norm_num) hu hu1 le_rfl hc01 hd01 le_rfl
      by_cases hve : v ≤ 2 / Real.sqrt 3
      · have hp2 := G_mvt_piece h12.le le_rfl (by linarith) hve hc1e hd1e (by norm_num)
        exact hglue hu hu1 (by linarith) hp1 hp2
      · have hp2 := G_mvt_piece h12.le le_rfl h12.le le_rfl hc1e hd1e (by norm_num)
        have hp3 := G_mvt_piece (by linarith) le_rfl (by linarith) le_rfl
          (hce v (by linarith)) (hde v) (by linarith)
        exact hglue hu hu1 (by linarith) hp1 (hglue (by norm_num) h12.le (by linarith) hp2 hp3)
  · by_cases hue : u ≤ 2 / Real.sqrt 3
    · by_cases hve : v ≤ 2 / Real.sqrt 3
      · exact G_mvt_piece h12.le (by linarith) huv hve hc1e hd1e (by norm_num)
      · have hp2 := G_mvt_piece h12.le (by linarith) hue le_rfl hc1e hd1e (by norm_num)
        have hp3 := G_mvt_piece (by linarith) le_rfl (by linarith) le_rfl
          (hce v (by linarith)) (hde v) (by linarith)
        exact hglue hu hue (by linarith) hp2 hp3
    · exact G_mvt_piece (by linarith) (by linarith) huv le_rfl
        (hce v (by linarith)) (hde v) (by linarith)

lemma riemann_sum_g_bounds {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 / Real.sqrt 3 ≤ (N : ℝ) * h) :
    Real.pi / 9 - h / 2 ≤ h * ∑ k ∈ Finset.Icc 1 N, g ((k : ℝ) * h) ∧
    h * ∑ k ∈ Finset.Icc 1 N, g ((k : ℝ) * h) ≤ Real.pi / 9 := by
  have h12 : (1 : ℝ) < 2 / Real.sqrt 3 := one_lt_two_div_sqrt_three
  have hGN : G ((N : ℝ) * h) = Real.pi / 9 := by
    by_cases heq : (N : ℝ) * h = 2 / Real.sqrt 3
    · rw [heq, G_eq_GMid h12.le le_rfl, GMid_at_end]
    · have hgt : 2 / Real.sqrt 3 < (N : ℝ) * h := lt_of_le_of_ne hN (Ne.symm heq)
      unfold G
      rw [if_neg (by linarith), if_neg (by linarith)]
  have hG0 : G 0 = 0 := by simp [G]
  have hg0 : g 0 = 1 / 2 := by simp [g]
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (G ((k : ℝ) * h) - G (((k - 1 : ℕ) : ℝ) * h)) =
      G ((n : ℝ) * h) - G 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  constructor
  · have hstep : ∀ k ∈ Finset.Icc 1 N,
        G ((k : ℝ) * h) - G (((k - 1 : ℕ) : ℝ) * h) ≤ h * g (((k - 1 : ℕ) : ℝ) * h) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      have hmvt := (G_mvt_bounds (u := ((k - 1 : ℕ) : ℝ) * h) (v := (k : ℝ) * h)
        (by positivity) (by rw [hcast]; nlinarith)).2
      have hdiff : (k : ℝ) * h - ((k - 1 : ℕ) : ℝ) * h = h := by rw [hcast]; ring
      rwa [hdiff] at hmvt
    have hsum1 : Real.pi / 9 ≤ ∑ k ∈ Finset.Icc 1 N, h * g (((k - 1 : ℕ) : ℝ) * h) := by
      calc Real.pi / 9 = G ((N : ℝ) * h) - G 0 := by rw [hGN, hG0, sub_zero]
        _ = ∑ k ∈ Finset.Icc 1 N, (G ((k : ℝ) * h) - G (((k - 1 : ℕ) : ℝ) * h)) :=
            (htele N).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 N, h * g (((k - 1 : ℕ) : ℝ) * h) := Finset.sum_le_sum hstep
    have hshift :
        ∑ k ∈ Finset.Icc 1 N, g (((k - 1 : ℕ) : ℝ) * h) =
        ∑ k ∈ Finset.range N, g ((k : ℝ) * h) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k1 hk1 k2 hk2 heq
        have h1 := (Finset.mem_Icc.mp hk1).1
        have h2 := (Finset.mem_Icc.mp hk2).1
        omega
      · intro j hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, ?_⟩
        omega
      · intro _ _; rfl
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      simp at hN
      linarith
    have hrange_split :
        ∑ k ∈ Finset.range N, g ((k : ℝ) * h) =
        g 0 + ∑ k ∈ Finset.Icc 1 (N - 1), g ((k : ℝ) * h) := by
      have h1 : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h1, Finset.sum_insert (by simp)]
      simp
    have hgN_nonneg : 0 ≤ g ((N : ℝ) * h) := by
      unfold g
      split_ifs with h1 h2
      · linarith
      · have : (N : ℝ) * h = 2 / Real.sqrt 3 := le_antisymm h2 hN
        rw [this]
        have := gMid_at_end
        unfold gMid at this
        linarith
      · exact le_rfl
    have hsub_le : ∑ k ∈ Finset.Icc 1 (N - 1), g ((k : ℝ) * h) ≤
        ∑ k ∈ Finset.Icc 1 N, g ((k : ℝ) * h) := by
      have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega)]
      linarith
    rw [← Finset.mul_sum, hshift, hrange_split, hg0] at hsum1
    nlinarith
  · have hstep : ∀ k ∈ Finset.Icc 1 N,
        h * g ((k : ℝ) * h) ≤ G ((k : ℝ) * h) - G (((k - 1 : ℕ) : ℝ) * h) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      have hmvt := (G_mvt_bounds (u := ((k - 1 : ℕ) : ℝ) * h) (v := (k : ℝ) * h)
        (by positivity) (by rw [hcast]; nlinarith)).1
      have hdiff : (k : ℝ) * h - ((k - 1 : ℕ) : ℝ) * h = h := by rw [hcast]; ring
      rwa [hdiff] at hmvt
    calc
      h * ∑ k ∈ Finset.Icc 1 N, g ((k : ℝ) * h)
        = ∑ k ∈ Finset.Icc 1 N, h * g ((k : ℝ) * h) := Finset.mul_sum ..
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (G ((k : ℝ) * h) - G (((k - 1 : ℕ) : ℝ) * h)) :=
          Finset.sum_le_sum hstep
      _ = G ((N : ℝ) * h) - G 0 := htele N
      _ = Real.pi / 9 := by rw [hGN, hG0, sub_zero]

noncomputable def P (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6

lemma sum_sq_Icc_one (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = P n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    unfold P
    push_cast
    ring

lemma sum_sq_Icc {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc (A + 1) B, (k : ℝ) ^ 2 = P B - P A := by
  have hunion : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Icc (A + 1) B := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have h := sum_sq_Icc_one B
  rw [hunion, Finset.sum_union hdisj, sum_sq_Icc_one] at h
  linarith

lemma abs_P_sub_cube_div_three {n : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (hlo : z - 1 ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ z) :
    |P n - z ^ 3 / 3| ≤ z ^ 2 + z := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hP : P n = (n : ℝ) ^ 3 / 3 + (n : ℝ) ^ 2 / 2 + (n : ℝ) / 6 := by
    unfold P; ring
  rw [hP, abs_le]
  have hdiff : z ^ 3 - (n : ℝ) ^ 3 = (z - (n : ℝ)) * (z ^ 2 + z * (n : ℝ) + (n : ℝ) ^ 2) := by ring
  have hzn : z - (n : ℝ) ≤ 1 := by linarith
  have hzn0 : 0 ≤ z - (n : ℝ) := by linarith
  have hquad : z ^ 2 + z * (n : ℝ) + (n : ℝ) ^ 2 ≤ 3 * z ^ 2 := by nlinarith
  have hcub_le : z ^ 3 - (n : ℝ) ^ 3 ≤ 3 * z ^ 2 := by
    rw [hdiff]
    nlinarith
  have hcub_ge : (n : ℝ) ^ 3 ≤ z ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg z]
  constructor
  · nlinarith
  · nlinarith

lemma inner_b_sum_le_one {M q r a : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha_pos : 0 < a) (hα1 : (a : ℝ) / Real.sqrt M ≤ 1) :
    |(∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2 then
          ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ)
        else 0) -
      (M : ℝ) / ((q * r : ℕ) : ℝ) * g ((a : ℝ) / Real.sqrt M)| ≤
      (M : ℝ) / (a : ℝ) + 5 * Real.sqrt M + (q : ℝ) := by
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  set α := (a : ℝ) / Real.sqrt M
  have ha2_le : a ^ 2 ≤ M := by
    have : (a : ℝ) ≤ Real.sqrt M := (div_le_one hsqM).mp hα1
    have : (a : ℝ) ^ 2 ≤ (M : ℝ) := by nlinarith [hsqM2]
    exact_mod_cast this
  have ha_le_2sq : (a : ℝ) ≤ 2 * Real.sqrt M := by
    have : (a : ℝ) ≤ Real.sqrt M := (div_le_one hsqM).mp hα1
    linarith
  set B := a / (2 * q)
  set x := (a : ℝ) / (2 * (q : ℝ))
  have hx_nonneg : 0 ≤ x := by positivity
  have hB_approx := nat_div_sub_real_approx (u := a) (v := 2 * q) (by omega)
  have hB_lo_strict : x - 1 < (B : ℝ) := by
    have := hB_approx.1
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this
    linarith
  have hB_lo : x - 1 ≤ (B : ℝ) := hB_lo_strict.le
  have hB_hi : (B : ℝ) ≤ x := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hB_approx.2
  have hB_le_M : B ≤ M := by
    have h1 : B ≤ a := Nat.div_le_self a (2 * q)
    nlinarith
  have hfilt : (Finset.Icc 1 M).filter (fun b1 => 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2) =
      Finset.Icc 1 B := by
    ext b1
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, _⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans hB_le_M⟩, ?_, by omega⟩
      have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)).mp h2
      linarith
  have hsum_eval :
      (∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2 then
          ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ)
        else 0) =
      ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * (B : ℝ) +
        ((q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ))) * P B := by
    rw [← Finset.sum_filter, hfilt]
    have hsplit : ∀ b1 ∈ Finset.Icc 1 B,
        ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ) =
        ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) +
          ((q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ))) * (b1 : ℝ) ^ 2 := by
      intro b1 _
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum, sum_sq_Icc_one]
    simp [mul_comm]
  have hmain_eval :
      (M : ℝ) / ((q * r : ℕ) : ℝ) * g α =
      ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * x +
        ((q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ))) * (x ^ 3 / 3) := by
    have hg1 : g α = 1 / 2 - 11 / 24 * α ^ 2 := by simp [g, hα1]
    rw [hg1]
    have hM_eq : (M : ℝ) = Real.sqrt M ^ 2 := hsqM2.symm
    push_cast
    simp only [x, α]
    rw [hM_eq, Real.sqrt_sq hsqM.le]
    field_simp [har.ne', hqr.ne', hrr.ne', hsqM.ne']
    ring
  rw [hsum_eval, hmain_eval]
  have hdiff_eq :
      (((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * (B : ℝ) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * P B) -
      (((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * x +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (x ^ 3 / 3)) =
      ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * ((B : ℝ) - x) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (P B - x ^ 3 / 3) := by ring
  rw [hdiff_eq]
  have h1 : |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * ((B : ℝ) - x)| ≤
      (M : ℝ) / (a : ℝ) := by
    rw [abs_mul]
    have hMa : 0 ≤ (M : ℝ) - (a : ℝ) ^ 2 := by
      have : (a : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast ha2_le
      linarith
    have hf1 : |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ))| ≤ (M : ℝ) / (a : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hMr_le : (M : ℝ) ≤ (M : ℝ) * (r : ℝ) := le_mul_of_one_le_right hMr.le hr1
      rw [div_le_div_iff₀ (by positivity) har]
      nlinarith [sq_nonneg (a : ℝ)]
    have hf2 : |(B : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h2 : |(q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (P B - x ^ 3 / 3)| ≤
      Real.sqrt M + (q : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)))]
    have hP := abs_P_sub_cube_div_three hx_nonneg hB_lo hB_hi
    have hmul : (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (x ^ 2 + x) =
        ((a : ℝ) / 4 + (q : ℝ) / 2) / (r : ℝ) := by
      simp only [x]
      field_simp [har.ne', hqr.ne', hrr.ne']
      ring
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv : ((a : ℝ) / 4 + (q : ℝ) / 2) / (r : ℝ) ≤ (a : ℝ) / 4 + (q : ℝ) / 2 :=
      div_le_self (by positivity) hr1
    calc
      (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * |P B - x ^ 3 / 3|
        ≤ (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (x ^ 2 + x) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = ((a : ℝ) / 4 + (q : ℝ) / 2) / (r : ℝ) := hmul
      _ ≤ (a : ℝ) / 4 + (q : ℝ) / 2 := hdiv
      _ ≤ Real.sqrt M + (q : ℝ) := by linarith
  calc
    |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * ((B : ℝ) - x) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (P B - x ^ 3 / 3)|
      ≤ |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * ((B : ℝ) - x)| +
        |(q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (P B - x ^ 3 / 3)| := abs_add_le ..
    _ ≤ (M : ℝ) / (a : ℝ) + (Real.sqrt M + (q : ℝ)) := by linarith
    _ ≤ (M : ℝ) / (a : ℝ) + 5 * Real.sqrt M + (q : ℝ) := by linarith

lemma g_gt_one_main_eval {M q r a : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha_pos : 0 < a) (hα1_gt : 1 < (a : ℝ) / Real.sqrt M)
    (hα_le : (a : ℝ) / Real.sqrt M ≤ 2 / Real.sqrt 3) :
    (M : ℝ) / ((q * r : ℕ) : ℝ) * g ((a : ℝ) / Real.sqrt M) =
      ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) *
        ((a : ℝ) / (2 * (q : ℝ)) - Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)) +
      ((q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ))) *
        (((a : ℝ) / (2 * (q : ℝ))) ^ 3 / 3 -
          (Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)) ^ 3 / 3) := by
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  set α := (a : ℝ) / Real.sqrt M
  have hα_pos : 0 < α := div_pos har hsqM
  have ha_eq : (a : ℝ) = α * Real.sqrt M := by simp only [α]; field_simp [hsqM.ne']
  rw [g_eq_gMid hα1_gt.le hα_le]
  unfold gMid
  have hsq_rel : Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) =
      Real.sqrt M * Real.sqrt (α ^ 2 - 1) := by
    have h1 : (a : ℝ) ^ 2 - (M : ℝ) = (M : ℝ) * (α ^ 2 - 1) := by
      rw [ha_eq, mul_pow, hsqM2]; ring
    rw [h1, Real.sqrt_mul hMr.le]
  have hα2 : 1 < α ^ 2 := one_lt_pow₀ hα1_gt (by norm_num)
  have hsq_u : Real.sqrt (α ^ 2 - 1) ^ 2 = α ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hu_pow3 : Real.sqrt (α ^ 2 - 1) ^ 3 = (α ^ 2 - 1) * Real.sqrt (α ^ 2 - 1) := by
    rw [pow_succ, hsq_u]
  have hs_pow3 : Real.sqrt M ^ 3 = (M : ℝ) * Real.sqrt M := by
    rw [pow_succ, hsqM2]
  rw [hsq_rel]
  have hy3 : (Real.sqrt M * Real.sqrt (α ^ 2 - 1) / (q : ℝ)) ^ 3 =
      (M : ℝ) * Real.sqrt M * (α ^ 2 - 1) * Real.sqrt (α ^ 2 - 1) / (q : ℝ) ^ 3 := by
    rw [div_pow, mul_pow, hs_pow3, hu_pow3]; ring
  rw [hy3, ha_eq]
  push_cast
  have hM_eq : (M : ℝ) = Real.sqrt M ^ 2 := hsqM2.symm
  rw [hM_eq, Real.sqrt_sq hsqM.le]
  field_simp [hα_pos.ne', hsqM.ne', hqr.ne', hrr.ne']
  ring

lemma inner_b_sum_gt_one_sum_eq {M q r a : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (h3a : 3 * a ^ 2 ≤ 4 * M) (hM_lt_a2 : (M : ℝ) < (a : ℝ) ^ 2)
    (hAlo_le_B : Nat.ceil (Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)) - 1 ≤ a / (2 * q)) :
    (∑ b1 ∈ Finset.Icc 1 M,
      if 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2 then
        ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ)
      else 0) =
    ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) *
      (((a / (2 * q) : ℕ) : ℝ) - ((Nat.ceil (Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)) - 1 : ℕ) : ℝ)) +
      ((q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ))) *
        (P (a / (2 * q)) - P (Nat.ceil (Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)) - 1)) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set B := a / (2 * q)
  set y := Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) hqr
  set Alo := Nat.ceil y - 1
  have hceil_pos : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
  have hAlo_succ : Alo + 1 = Nat.ceil y := Nat.sub_add_cancel hceil_pos
  have hB_le_M : B ≤ M := by
    have h1 : 2 * q * B ≤ a := by simpa [B, mul_comm] using Nat.div_mul_le_self a (2 * q)
    have hB_le : 2 * B ≤ a := (Nat.mul_le_mul_right B (by omega : 2 ≤ 2 * q)).trans h1
    have h2 : 12 * B ^ 2 ≤ 4 * M := by nlinarith
    nlinarith
  have hfilt : (Finset.Icc 1 M).filter (fun b1 => 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2) =
      Finset.Icc (Alo + 1) B := by
    ext b1
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, _⟩, h2, h3⟩
      refine ⟨?_, (Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)).mpr (by linarith)⟩
      rw [hAlo_succ, Nat.ceil_le]
      simp only [y]
      rw [div_le_iff₀ hqr]
      have h3r : (a : ℝ) ^ 2 - (M : ℝ) ≤ ((b1 : ℝ) * (q : ℝ)) ^ 2 := by
        have : (a : ℝ) ^ 2 ≤ (M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h3
        push_cast at this
        nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (b1 : ℝ) * (q : ℝ))]
      exact Real.sqrt_le_sqrt h3r
    · rintro ⟨h1, h2⟩
      have h2' : 2 * q * b1 ≤ a := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)).mp h2
        linarith
      refine ⟨⟨by omega, h2.trans hB_le_M⟩, h2', ?_⟩
      rw [hAlo_succ] at h1
      have hy_le_b : y ≤ (b1 : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast h1)
      have hsq_le : Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) ≤ (q : ℝ) * (b1 : ℝ) := by
        simp only [y] at hy_le_b
        have := (div_le_iff₀ hqr).mp hy_le_b
        linarith
      have h3r : (a : ℝ) ^ 2 - (M : ℝ) ≤ ((q * b1 : ℕ) : ℝ) ^ 2 := by
        have hsq1 : Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) ^ 2 = (a : ℝ) ^ 2 - (M : ℝ) :=
          Real.sq_sqrt (by linarith)
        push_cast
        nlinarith [Real.sqrt_nonneg ((a : ℝ) ^ 2 - (M : ℝ))]
      have h3r' : (a : ℝ) ^ 2 ≤ (M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 := by linarith
      exact_mod_cast h3r'
  rw [← Finset.sum_filter, hfilt]
  have hsplit : ∀ b1 ∈ Finset.Icc (Alo + 1) B,
      ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ) =
      ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) +
        ((q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ))) * (b1 : ℝ) ^ 2 := by
    intro b1 _; push_cast; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum, sum_sq_Icc hAlo_le_B]
  have hcard : B + 1 - (Alo + 1) = B - Alo := by omega
  rw [hcard, Nat.cast_sub hAlo_le_B]
  ring

lemma inner_b_sum_gt_one {M q r a : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha_pos : 0 < a) (hα1_gt : 1 < (a : ℝ) / Real.sqrt M)
    (hα_le : (a : ℝ) / Real.sqrt M ≤ 2 / Real.sqrt 3) :
    |(∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2 then
          ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ)
        else 0) -
      (M : ℝ) / ((q * r : ℕ) : ℝ) * g ((a : ℝ) / Real.sqrt M)| ≤
      (M : ℝ) / (a : ℝ) + 5 * Real.sqrt M + (q : ℝ) := by
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  have h3a : 3 * a ^ 2 ≤ 4 * M := by
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (a : ℝ) * Real.sqrt 3 ≤ 2 * Real.sqrt M := by
      have := (div_le_div_iff₀ hsqM h3).mp hα_le
      linarith
    have h2 : ((a : ℝ) * Real.sqrt 3) ^ 2 ≤ (2 * Real.sqrt M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3' : 3 * (a : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
      calc 3 * (a : ℝ) ^ 2 = ((a : ℝ) * Real.sqrt 3) ^ 2 := by rw [mul_pow, hsq3]; ring
        _ ≤ (2 * Real.sqrt M) ^ 2 := h2
        _ = 4 * (M : ℝ) := by rw [mul_pow, hsqM2]; ring
    exact_mod_cast h3'
  have ha_le_2sq : (a : ℝ) ≤ 2 * Real.sqrt M := by
    have h3a_r : 3 * (a : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by exact_mod_cast h3a
    nlinarith [hsqM2]
  set B := a / (2 * q)
  set x := (a : ℝ) / (2 * (q : ℝ))
  have hx_nonneg : 0 ≤ x := by positivity
  have hB_approx := nat_div_sub_real_approx (u := a) (v := 2 * q) (by omega)
  have hB_lo_strict : x - 1 < (B : ℝ) := by
    have := hB_approx.1
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this
    linarith
  have hB_lo : x - 1 ≤ (B : ℝ) := hB_lo_strict.le
  have hB_hi : (B : ℝ) ≤ x := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hB_approx.2
  have ha_gt_sq : Real.sqrt M < (a : ℝ) := (one_lt_div hsqM).mp hα1_gt
  have hM_lt_a2 : (M : ℝ) < (a : ℝ) ^ 2 := by nlinarith [hsqM2]
  set y := Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) / (q : ℝ)
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) hqr
  have hy_le_x : y ≤ x := by
    simp only [y, x]
    rw [div_le_div_iff₀ hqr (by positivity)]
    have h3a_r : 3 * (a : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by exact_mod_cast h3a
    have hsq_le : (a : ℝ) ^ 2 - (M : ℝ) ≤ ((a : ℝ) / 2) ^ 2 := by nlinarith
    have h1 : Real.sqrt ((a : ℝ) ^ 2 - (M : ℝ)) ≤ (a : ℝ) / 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) / 2)]
      exact Real.sqrt_le_sqrt hsq_le
    nlinarith
  set Alo := Nat.ceil y - 1
  have hceil_pos : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
  have hAlo_succ : Alo + 1 = Nat.ceil y := Nat.sub_add_cancel hceil_pos
  have hAlo_hi : (Alo : ℝ) ≤ y := by
    by_contra hgt
    have h1 : y < (Alo : ℝ) := not_le.mp hgt
    have h2 : Nat.ceil y ≤ Alo := Nat.ceil_le.mpr h1.le
    omega
  have hAlo_lo : y - 1 ≤ (Alo : ℝ) := by
    have h1 : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
    rw [← hAlo_succ, Nat.cast_add, Nat.cast_one] at h1
    linarith
  have hAlo_le_B : Alo ≤ B := by
    have hlt : (Alo : ℝ) < (B : ℝ) + 1 := by linarith [hAlo_hi, hy_le_x, hB_lo_strict]
    have hlt_n : Alo < B + 1 := by exact_mod_cast hlt
    omega
  have hsum_eval := inner_b_sum_gt_one_sum_eq (r := r) hM hq h3a hM_lt_a2 hAlo_le_B
  have hmain_eval := g_gt_one_main_eval hM hq hr ha_pos hα1_gt hα_le
  rw [hsum_eval, hmain_eval]
  have hdiff_eq :
      (((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * ((B : ℝ) - (Alo : ℝ)) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (P B - P Alo)) -
      (((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * (x - y) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (x ^ 3 / 3 - y ^ 3 / 3)) =
      ((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * (((B : ℝ) - x) - ((Alo : ℝ) - y)) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * ((P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3)) := by
    ring
  rw [hdiff_eq]
  have h1 : |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) *
      (((B : ℝ) - x) - ((Alo : ℝ) - y))| ≤ 2 * Real.sqrt M := by
    rw [abs_mul]
    have h3a_r : 3 * (a : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by exact_mod_cast h3a
    have hMa : |(M : ℝ) - (a : ℝ) ^ 2| ≤ (M : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hf1 : |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ))| ≤ Real.sqrt M := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (a : ℝ) * (r : ℝ)),
        div_le_iff₀ (by positivity)]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have har_ge : (a : ℝ) ≤ (a : ℝ) * (r : ℝ) := le_mul_of_one_le_right har.le hr1
      calc |(M : ℝ) - (a : ℝ) ^ 2| ≤ (M : ℝ) := hMa
        _ = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hMr.le).symm
        _ ≤ Real.sqrt M * (a : ℝ) := mul_le_mul_of_nonneg_left ha_gt_sq.le hsqM.le
        _ ≤ Real.sqrt M * ((a : ℝ) * (r : ℝ)) := mul_le_mul_of_nonneg_left har_ge hsqM.le
    have hf2 : |((B : ℝ) - x) - ((Alo : ℝ) - y)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul hf1 hf2 (abs_nonneg _) hsqM.le).trans_eq (mul_comm _ _)
  have h2 : |(q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) *
      ((P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3))| ≤ 2 * Real.sqrt M + (q : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)))]
    have hPB := abs_P_sub_cube_div_three hx_nonneg hB_lo hB_hi
    have hPA := abs_P_sub_cube_div_three hy_pos.le hAlo_lo hAlo_hi
    have hsub : |(P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3)| ≤ 2 * (x ^ 2 + x) := by
      have hy2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy_pos.le hy_le_x 2
      calc |(P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3)|
          ≤ |P B - x ^ 3 / 3| + |P Alo - y ^ 3 / 3| := abs_sub ..
        _ ≤ (x ^ 2 + x) + (y ^ 2 + y) := by linarith
        _ ≤ 2 * (x ^ 2 + x) := by linarith
    have hmul : (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (2 * (x ^ 2 + x)) =
        ((a : ℝ) / 2 + (q : ℝ)) / (r : ℝ) := by
      simp only [x]
      field_simp [har.ne', hqr.ne', hrr.ne']
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv : ((a : ℝ) / 2 + (q : ℝ)) / (r : ℝ) ≤ (a : ℝ) / 2 + (q : ℝ) :=
      div_le_self (by positivity) hr1
    calc
      (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * |(P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3)|
        ≤ (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * (2 * (x ^ 2 + x)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = ((a : ℝ) / 2 + (q : ℝ)) / (r : ℝ) := hmul
      _ ≤ (a : ℝ) / 2 + (q : ℝ) := hdiv
      _ ≤ 2 * Real.sqrt M + (q : ℝ) := by linarith
  calc
    |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) * (((B : ℝ) - x) - ((Alo : ℝ) - y)) +
        (q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) * ((P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3))|
      ≤ |((M : ℝ) - (a : ℝ) ^ 2) / ((a : ℝ) * (r : ℝ)) *
          (((B : ℝ) - x) - ((Alo : ℝ) - y))| +
        |(q : ℝ) ^ 2 / ((a : ℝ) * (r : ℝ)) *
          ((P B - x ^ 3 / 3) - (P Alo - y ^ 3 / 3))| := abs_add_le ..
    _ ≤ 2 * Real.sqrt M + (2 * Real.sqrt M + (q : ℝ)) := by linarith
    _ ≤ (M : ℝ) / (a : ℝ) + 5 * Real.sqrt M + (q : ℝ) := by
        have : (0 : ℝ) ≤ (M : ℝ) / (a : ℝ) := by positivity
        linarith

lemma inner_b_sum_approx {M p q r a1 : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (ha1 : 1 ≤ a1) :
    |(∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
          ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - ((p * a1 : ℕ) : ℝ) ^ 2) /
            ((p * a1 * r : ℕ) : ℝ)
        else 0) -
      (M : ℝ) / ((q * r : ℕ) : ℝ) * g (((p * a1 : ℕ) : ℝ) / Real.sqrt M)| ≤
      (M : ℝ) / ((p * a1 : ℕ) : ℝ) + 5 * Real.sqrt M + (q : ℝ) := by
  set a := p * a1
  have ha_pos : 0 < a := Nat.mul_pos hp ha1
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  set α := (a : ℝ) / Real.sqrt M
  by_cases hbig : 2 / Real.sqrt 3 < α
  · have h3a : 4 * M < 3 * a ^ 2 := by
      have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h1 : 2 * Real.sqrt M < (a : ℝ) * Real.sqrt 3 := by
        have := (div_lt_div_iff₀ h3 hsqM).mp hbig
        linarith
      have h2 : (2 * Real.sqrt M) ^ 2 < ((a : ℝ) * Real.sqrt 3) ^ 2 := by nlinarith
      have h3' : 4 * (M : ℝ) < 3 * (a : ℝ) ^ 2 := by
        calc 4 * (M : ℝ) = (2 * Real.sqrt M) ^ 2 := by rw [mul_pow, hsqM2]; ring
          _ < ((a : ℝ) * Real.sqrt 3) ^ 2 := h2
          _ = 3 * (a : ℝ) ^ 2 := by rw [mul_pow, hsq3]; ring
      exact_mod_cast h3'
    have hsum0 : (∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ a ∧ a ^ 2 ≤ M + (q * b1) ^ 2 then
          ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - (a : ℝ) ^ 2) / ((a * r : ℕ) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun b1 _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have h1' : 2 * (q * b1) ≤ a := by linarith
      have h4 : 4 * (q * b1) ^ 2 ≤ a ^ 2 := by
        calc 4 * (q * b1) ^ 2 = (2 * (q * b1)) * (2 * (q * b1)) := by ring
          _ ≤ a * a := Nat.mul_le_mul h1' h1'
          _ = a ^ 2 := by ring
      omega
    have hg0 : g α = 0 := by
      unfold g
      rw [if_neg (by linarith [one_lt_two_div_sqrt_three]), if_neg (not_le.mpr hbig)]
    rw [hsum0, hg0, mul_zero, sub_zero, abs_zero]
    positivity
  · by_cases hα1 : α ≤ 1
    · exact inner_b_sum_le_one hM hq hr ha_pos hα1
    · exact inner_b_sum_gt_one hM hq hr ha_pos (not_le.mp hα1) (not_lt.mp hbig)

noncomputable def S1_val (M p q r : ℕ) : ℝ :=
  ∑ a1 ∈ Finset.Icc 1 (Nat.sqrt (4 * M)), ∑ b1 ∈ Finset.Icc 1 M,
    if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
      ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - ((p * a1 : ℕ) : ℝ) ^ 2) /
        ((p * a1 * r : ℕ) : ℝ)
    else 0

noncomputable def S2_val (M p q r : ℕ) : ℝ :=
  (M : ℝ) / ((q * r : ℕ) : ℝ) *
    ∑ a1 ∈ Finset.Icc 1 (Nat.sqrt (4 * M)), g ((a1 : ℝ) * ((p : ℝ) / Real.sqrt M))

lemma L_sub_S1_bound {M p q r : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    |(L M p q r : ℝ) - S1_val M p q r| ≤ 2 * (M : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  set K := Nat.sqrt (4 * M)
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt M := by
    have h1 : (K : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le (4 * M)
    nlinarith [hsqM2, show (0 : ℝ) ≤ K by positivity]
  have hK_sub : Finset.Icc 1 K ⊆ Finset.Icc 1 (2 * M) := by
    intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    have : K * K ≤ 4 * M := Nat.sqrt_le (4 * M)
    exact Finset.mem_Icc.mpr ⟨h1, by nlinarith⟩
  have hL_cut :
      (L M p q r : ℝ) =
      ∑ a1 ∈ Finset.Icc 1 K, ∑ b1 ∈ Finset.Icc 1 M,
        if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
          (((M + (q * b1) ^ 2) / (p * a1 * r) - (p * a1) / r : ℕ) : ℝ)
        else 0 := by
    rw [L_eq_double_sum hp hq hr]
    push_cast
    symm
    refine Finset.sum_subset hK_sub fun a1 ha1 hnot => ?_
    have hgt : K < a1 := by
      have h1 := (Finset.mem_Icc.mp ha1).1
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    refine Finset.sum_eq_zero fun b1 _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have h1' : 2 * (q * b1) ≤ p * a1 := by linarith
    have h4 : 4 * (q * b1) ^ 2 ≤ (p * a1) ^ 2 := by
      calc 4 * (q * b1) ^ 2 = (2 * (q * b1)) * (2 * (q * b1)) := by ring
        _ ≤ (p * a1) * (p * a1) := Nat.mul_le_mul h1' h1'
        _ = (p * a1) ^ 2 := by ring
    have h3 : 3 * (p * a1) ^ 2 ≤ 4 * M := by nlinarith
    have hpa1 : a1 ≤ p * a1 := Nat.le_mul_of_pos_left a1 hp
    have ha1_sq : a1 ^ 2 ≤ 4 * M := by nlinarith
    have := Nat.le_sqrt.mpr (by simpa [sq] using ha1_sq)
    omega
  unfold S1_val
  rw [hL_cut, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    ∑ a1 ∈ Finset.Icc 1 K,
          |∑ b1 ∈ Finset.Icc 1 M,
            (if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
              (((M + (q * b1) ^ 2) / (p * a1 * r) - (p * a1) / r : ℕ) : ℝ)
            else 0) -
          ∑ b1 ∈ Finset.Icc 1 M,
            (if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
              ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - ((p * a1 : ℕ) : ℝ) ^ 2) /
                ((p * a1 * r : ℕ) : ℝ)
            else 0)|
      ≤ ∑ _a1 ∈ Finset.Icc 1 K, Real.sqrt M := by
        refine Finset.sum_le_sum fun a1 ha1 => ?_
        have ha1_pos : 1 ≤ a1 := (Finset.mem_Icc.mp ha1).1
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        calc
          ∑ b1 ∈ Finset.Icc 1 M, _
            ≤ ∑ b1 ∈ Finset.Icc 1 M,
                if b1 ≤ Nat.sqrt M then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun b1 _ => ?_
              by_cases hc : 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2
              · have hb1_sq : b1 ^ 2 ≤ M := by
                  have h1' : 2 * (q * b1) ≤ p * a1 := by linarith [hc.1]
                  have h4 : 4 * (q * b1) ^ 2 ≤ (p * a1) ^ 2 := by
                    calc 4 * (q * b1) ^ 2 = (2 * (q * b1)) * (2 * (q * b1)) := by ring
                      _ ≤ (p * a1) * (p * a1) := Nat.mul_le_mul h1' h1'
                      _ = (p * a1) ^ 2 := by ring
                  have h3 : 3 * (p * a1) ^ 2 ≤ 4 * M := by nlinarith [hc.2]
                  have hqb1 : b1 ≤ q * b1 := Nat.le_mul_of_pos_left b1 hq
                  nlinarith
                have hb1_le : b1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using hb1_sq)
                rw [if_pos hc, if_pos hc, if_pos hb1_le]
                exact abs_floor_diff_approx hp hr ha1_pos hc.2
              · rw [if_neg hc, if_neg hc, sub_self, abs_zero]
                split_ifs <;> norm_num
          _ = ((Nat.sqrt M : ℕ) : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hfilt : (Finset.Icc 1 M).filter (· ≤ Nat.sqrt M) =
                  Finset.Icc 1 (Nat.sqrt M) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
                have := Nat.sqrt_le_self M; omega
              rw [hfilt, Nat.card_Icc]; simp
          _ ≤ Real.sqrt M := by
              have : ((Nat.sqrt M : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) := by
                rw [sq]; exact_mod_cast Nat.sqrt_le M
              rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Nat.sqrt M)]
              exact Real.sqrt_le_sqrt this
    _ = (K : ℝ) * Real.sqrt M := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ (2 * Real.sqrt M) * Real.sqrt M := mul_le_mul_of_nonneg_right hK_le hsqM.le
    _ = 2 * (M : ℝ) := by nlinarith [hsqM2]

lemma S1_sub_S2_bound {M p q r : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    |S1_val M p q r - S2_val M p q r| ≤
      4 * (M : ℝ) * Real.sqrt (Real.sqrt M) + (10 + 2 * (q : ℝ)) * (M : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  set K := Nat.sqrt (4 * M)
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt M := by
    have h1 : (K : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le (4 * M)
    nlinarith [hsqM2, show (0 : ℝ) ≤ K by positivity]
  have hS2_eq : S2_val M p q r = ∑ a1 ∈ Finset.Icc 1 K,
      (M : ℝ) / ((q * r : ℕ) : ℝ) * g (((p * a1 : ℕ) : ℝ) / Real.sqrt M) := by
    unfold S2_val
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    push_cast
    ring
  unfold S1_val
  rw [hS2_eq, ← Finset.sum_sub_distrib]
  have hsum_err :
      |∑ a1 ∈ Finset.Icc 1 K,
        ((∑ b1 ∈ Finset.Icc 1 M,
          if 2 * q * b1 ≤ p * a1 ∧ (p * a1) ^ 2 ≤ M + (q * b1) ^ 2 then
            ((M : ℝ) + ((q * b1 : ℕ) : ℝ) ^ 2 - ((p * a1 : ℕ) : ℝ) ^ 2) /
              ((p * a1 * r : ℕ) : ℝ)
          else 0) -
        (M : ℝ) / ((q * r : ℕ) : ℝ) * g (((p * a1 : ℕ) : ℝ) / Real.sqrt M))| ≤
      ∑ a1 ∈ Finset.Icc 1 K, ((M : ℝ) / (a1 : ℝ) + 5 * Real.sqrt M + (q : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a1 ha1 => ?_)
    have ha1_pos : 1 ≤ a1 := (Finset.mem_Icc.mp ha1).1
    have happ := inner_b_sum_approx hM hp hq hr ha1_pos
    have hpa_ge : (a1 : ℝ) ≤ ((p * a1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left a1 hp
    have hdiv_le : (M : ℝ) / ((p * a1 : ℕ) : ℝ) ≤ (M : ℝ) / (a1 : ℝ) :=
      div_le_div_of_nonneg_left hMr.le (by positivity) hpa_ge
    linarith
  have hsum_inv : ∑ a1 ∈ Finset.Icc 1 K, (M : ℝ) / (a1 : ℝ) ≤
      4 * (M : ℝ) * Real.sqrt (Real.sqrt M) := by
    have h1 : ∑ a1 ∈ Finset.Icc 1 K, (M : ℝ) / (a1 : ℝ) =
        (M : ℝ) * ∑ a1 ∈ Finset.Icc 1 K, (1 : ℝ) / (a1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have h2 := sum_inv_Icc_le_two_sqrt K
    have hsqK : Real.sqrt K ≤ 2 * Real.sqrt (Real.sqrt M) := by
      have : Real.sqrt K ≤ Real.sqrt (2 * Real.sqrt M) := Real.sqrt_le_sqrt hK_le
      have h2le : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      rw [Real.sqrt_mul (by norm_num)] at this
      nlinarith [Real.sqrt_nonneg (Real.sqrt M)]
    nlinarith
  have hsum_c : ∑ _a1 ∈ Finset.Icc 1 K, (5 * Real.sqrt M + (q : ℝ)) ≤
      (10 + 2 * (q : ℝ)) * (M : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    have h1sq : (1 : ℝ) ≤ Real.sqrt M := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith [hsqM2]
    have hsq_le_M : Real.sqrt M ≤ (M : ℝ) := by nlinarith [h1sq, hsqM2]
    calc
      (K : ℝ) * (5 * Real.sqrt M + (q : ℝ))
        ≤ (2 * Real.sqrt M) * (5 * Real.sqrt M + (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 10 * (M : ℝ) + 2 * (q : ℝ) * Real.sqrt M := by nlinarith [hsqM2]
      _ ≤ 10 * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ) := by nlinarith [hqr, hsq_le_M]
      _ = (10 + 2 * (q : ℝ)) * (M : ℝ) := by ring
  have hsplit_sum :
      ∑ a1 ∈ Finset.Icc 1 K, ((M : ℝ) / (a1 : ℝ) + 5 * Real.sqrt M + (q : ℝ)) =
      (∑ a1 ∈ Finset.Icc 1 K, (M : ℝ) / (a1 : ℝ)) +
      ∑ _a1 ∈ Finset.Icc 1 K, (5 * Real.sqrt M + (q : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  linarith

lemma S2_sub_main_bound {M p q r : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    |S2_val M p q r / ((M : ℝ) * Real.sqrt M) -
      Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ))| ≤ (p : ℝ) / Real.sqrt M := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
  have hsqM2 : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMr.le
  set K := Nat.sqrt (4 * M)
  set h := (p : ℝ) / Real.sqrt M
  have hh : 0 < h := div_pos hpr hsqM
  have hK_ge : 2 / Real.sqrt 3 ≤ (K : ℝ) * h := by
    have hK1 : 2 * Real.sqrt M - 1 < (K : ℝ) := by
      have hlt : 4 * M < (K + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt (4 * M)
        simpa [sq] using this
      have hltr : (2 * Real.sqrt M) ^ 2 < ((K : ℝ) + 1) ^ 2 := by
        calc (2 * Real.sqrt M) ^ 2 = 4 * (M : ℝ) := by rw [mul_pow, hsqM2]; ring
          _ < ((K : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      nlinarith [show (0 : ℝ) ≤ K by positivity]
    by_cases hM4 : 4 ≤ M
    · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : 2 / Real.sqrt 3 ≤ (2 * Real.sqrt M - 1) / Real.sqrt M := by
        have hsq2 : 2 ≤ Real.sqrt M := by
          have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
          nlinarith [hsqM2]
        rw [div_le_div_iff₀ h3 hsqM]
        have h3ge : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by nlinarith [hsq3]
        nlinarith
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have : (2 * Real.sqrt M - 1) / Real.sqrt M ≤ (K : ℝ) * h := by
        simp only [h]
        rw [mul_div_assoc', div_le_div_iff₀ hsqM hsqM]
        have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
        have hKp : (K : ℝ) ≤ (K : ℝ) * (p : ℝ) := le_mul_of_one_le_right hK_nonneg hp1
        nlinarith
      linarith
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by
        have h4M : 4 ≤ 4 * M := by omega
        have : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
        exact_mod_cast this
      have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hM3 : (M : ℝ) ≤ 3 := by exact_mod_cast (show M ≤ 3 by omega)
      have hsqM_le : Real.sqrt M ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hM3
      have hKp : (2 : ℝ) ≤ (K : ℝ) * (p : ℝ) := by nlinarith
      simp only [h]
      rw [mul_div_assoc', div_le_div_iff₀ h3 hsqM]
      nlinarith
  have hRiem := riemann_sum_g_bounds hh hK_ge
  have hS2_div : S2_val M p q r / ((M : ℝ) * Real.sqrt M) =
      (1 / ((p : ℝ) * (q : ℝ) * (r : ℝ))) * (h * ∑ a1 ∈ Finset.Icc 1 K, g ((a1 : ℝ) * h)) := by
    unfold S2_val
    simp only [h, Nat.cast_mul]
    field_simp [hMr.ne', hsqM.ne', hpr.ne', hqr.ne', hrr.ne']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ring
  rw [hS2_div]
  have hconst : Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ)) =
      (1 / ((p : ℝ) * (q : ℝ) * (r : ℝ))) * (Real.pi / 9) := by ring
  rw [hconst, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have h1 : |h * ∑ a1 ∈ Finset.Icc 1 K, g ((a1 : ℝ) * h) - Real.pi / 9| ≤ h / 2 := by
    rw [abs_le]; constructor <;> linarith [hRiem.1, hRiem.2]
  have hpqr : (1 : ℝ) ≤ (p : ℝ) * (q : ℝ) * (r : ℝ) := by
    have h1' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h3' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpq : (1 : ℝ) ≤ (p : ℝ) * (q : ℝ) := by nlinarith
    nlinarith
  have hinv : 1 / ((p : ℝ) * (q : ℝ) * (r : ℝ)) ≤ 1 := div_le_one_of_le₀ hpqr (by positivity)
  calc
    1 / ((p : ℝ) * (q : ℝ) * (r : ℝ)) *
        |h * ∑ a1 ∈ Finset.Icc 1 K, g ((a1 : ℝ) * h) - Real.pi / 9|
      ≤ 1 * (h / 2) := mul_le_mul hinv h1 (abs_nonneg _) zero_le_one
    _ ≤ (p : ℝ) / Real.sqrt M := by simp only [h]; linarith

lemma tendsto_L_div {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    Tendsto (fun M : ℕ => (L M p q r : ℝ) / ((M : ℝ) * Real.sqrt M))
      atTop (nhds (Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ)))) := by
  have hbound : ∀ M : ℕ, 1 ≤ M →
      |(L M p q r : ℝ) / ((M : ℝ) * Real.sqrt M) -
        Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ))| ≤
      4 / Real.sqrt (Real.sqrt M) + (16 + 2 * (q : ℝ) + (p : ℝ)) / Real.sqrt M := by
    intro M hM
    have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMr
    have hden : 0 < (M : ℝ) * Real.sqrt M := mul_pos hMr hsqM
    have hE1 := L_sub_S1_bound hM hp hq hr
    have hE2 := S1_sub_S2_bound hM hp hq hr
    have hE3 := S2_sub_main_bound hM hp hq hr
    have htri :
        |(L M p q r : ℝ) / ((M : ℝ) * Real.sqrt M) -
          Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ))| ≤
        |(L M p q r : ℝ) - S1_val M p q r| / ((M : ℝ) * Real.sqrt M) +
        |S1_val M p q r - S2_val M p q r| / ((M : ℝ) * Real.sqrt M) +
        |S2_val M p q r / ((M : ℝ) * Real.sqrt M) -
          Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ))| := by
      have hdecomp :
          (L M p q r : ℝ) / ((M : ℝ) * Real.sqrt M) -
            Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ)) =
          ((L M p q r : ℝ) - S1_val M p q r) / ((M : ℝ) * Real.sqrt M) +
          (S1_val M p q r - S2_val M p q r) / ((M : ℝ) * Real.sqrt M) +
          (S2_val M p q r / ((M : ℝ) * Real.sqrt M) -
            Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ))) := by
        ring
      rw [hdecomp]
      have hstep1 := abs_add_le
        (((L M p q r : ℝ) - S1_val M p q r) / ((M : ℝ) * Real.sqrt M) +
          (S1_val M p q r - S2_val M p q r) / ((M : ℝ) * Real.sqrt M))
        (S2_val M p q r / ((M : ℝ) * Real.sqrt M) -
          Real.pi / (9 * (p : ℝ) * (q : ℝ) * (r : ℝ)))
      have hstep2 := abs_add_le
        (((L M p q r : ℝ) - S1_val M p q r) / ((M : ℝ) * Real.sqrt M))
        ((S1_val M p q r - S2_val M p q r) / ((M : ℝ) * Real.sqrt M))
      rw [abs_div, abs_div, abs_of_pos hden] at hstep2
      linarith
    have hE1' : |(L M p q r : ℝ) - S1_val M p q r| / ((M : ℝ) * Real.sqrt M) ≤
        2 / Real.sqrt M := by
      rw [div_le_div_iff₀ hden hsqM]
      nlinarith
    have hE2' : |S1_val M p q r - S2_val M p q r| / ((M : ℝ) * Real.sqrt M) ≤
        4 / Real.sqrt (Real.sqrt M) + (10 + 2 * (q : ℝ)) / Real.sqrt M := by
      rw [div_le_iff₀ hden]
      have hss_sq : Real.sqrt (Real.sqrt M) * Real.sqrt (Real.sqrt M) = Real.sqrt M :=
        Real.mul_self_sqrt hsqM.le
      have hss_ne : Real.sqrt (Real.sqrt M) ≠ 0 := (Real.sqrt_pos.mpr hsqM).ne'
      have hrhs :
          (4 / Real.sqrt (Real.sqrt M) + (10 + 2 * (q : ℝ)) / Real.sqrt M) *
            ((M : ℝ) * Real.sqrt M) =
          4 * (M : ℝ) * Real.sqrt (Real.sqrt M) + (10 + 2 * (q : ℝ)) * (M : ℝ) := by
        field_simp [hss_ne, hsqM.ne']
        nlinarith [hss_sq]
      linarith
    have h12_le : 2 / Real.sqrt M + (10 + 2 * (q : ℝ)) / Real.sqrt M + (p : ℝ) / Real.sqrt M ≤
        (16 + 2 * (q : ℝ) + (p : ℝ)) / Real.sqrt M := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hsqM.le
    linarith
  have hzero : Tendsto
      (fun M : ℕ => 4 / Real.sqrt (Real.sqrt M) + (16 + 2 * (q : ℝ) + (p : ℝ)) / Real.sqrt M)
      atTop (nhds 0) := by
    have hsq : Tendsto (fun M : ℕ => Real.sqrt (M : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hsqsq : Tendsto (fun M : ℕ => Real.sqrt (Real.sqrt (M : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hsq
    have h1 : Tendsto (fun M : ℕ => 4 / Real.sqrt (Real.sqrt (M : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqsq
    have h2 : Tendsto (fun M : ℕ => (16 + 2 * (q : ℝ) + (p : ℝ)) / Real.sqrt (M : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsq
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hzero |> tendsto_sub_nhds_zero_iff.mp
  filter_upwards [eventually_ge_atTop 1] with M hM
  simpa [Real.norm_eq_abs] using hbound M hM

/-! Part 6: Exact evaluation of the Moebius series -/

lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := by
    by_cases hsf : Squarefree n
    · rw [moebius_apply_of_squarefree hsf]
      simp [abs_pow]
    · rw [moebius_eq_zero_of_not_squarefree hsf]
      norm_num
  exact_mod_cast h

lemma summable_moebius_div_sq : Summable (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) := by
  refine hasSum_zeta_two.summable.of_norm_bounded fun d => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact div_le_div_of_nonneg_right (abs_moebius_le_one d) (sq_nonneg (d : ℝ))

lemma tsum_fiberwise_real {α β : Type*} {f : α → ℝ} (hf : Summable f) (F : α → β) :
    (∑' b : β, ∑' p : F ⁻¹' {b}, f p.1) = ∑' a : α, f a := by
  have hsig : HasSum (fun s : Σ b : β, F ⁻¹' {b} => f s.2.1) (∑' a : α, f a) :=
    (Equiv.sigmaFiberEquiv F).hasSum_iff.mpr hf.hasSum
  have hfib : ∀ b : β, HasSum (fun p : F ⁻¹' {b} => f p.1) (∑' p : F ⁻¹' {b}, f p.1) :=
    fun b => (hf.comp_injective Subtype.val_injective).hasSum
  exact (hsig.sigma hfib).tsum_eq

lemma tsum_moebius_div_sq :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hz : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hprod_sum :
      Summable (fun p : ℕ × ℕ => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
    refine (hasSum_zeta_two.summable.mul_of_nonneg hasSum_zeta_two.summable
      (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (p.1 : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p.2 : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (sq_nonneg (p.1 : ℝ)))
      (by positivity)
  have hmul : (∑' a : ℕ, (μ a : ℝ) / (a : ℝ) ^ 2) * (∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2) = 1 := by
    rw [tsum_mul_tsum_of_summable_norm summable_moebius_div_sq.norm hasSum_zeta_two.summable.norm]
    rw [← tsum_fiberwise_real hprod_sum (fun p : ℕ × ℕ => p.1 * p.2)]
    have hfib : ∀ n : ℕ,
        ∑' p : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n},
          ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * (1 / (p.1.2 : ℝ) ^ 2) =
        if n = 1 then (1 : ℝ) else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have hzero : ∀ p : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {0},
            ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * (1 / (p.1.2 : ℝ) ^ 2) = 0 := by
          intro ⟨⟨a, b⟩, hab⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hab
          rcases Nat.mul_eq_zero.mp hab with rfl | rfl <;> simp
        rw [tsum_congr hzero, tsum_zero]; simp
      · have hfin : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n} = (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
          ext ⟨a, b⟩
          simp [Nat.mem_divisorsAntidiagonal, hn]
        have hsum_eq :
            ∑' p : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n},
              ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * (1 / (p.1.2 : ℝ) ^ 2) =
            ∑ p ∈ n.divisorsAntidiagonal,
              ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) := by
          rw [tsum_subtype ((fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n})
            (fun p : ℕ × ℕ => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)), hfin]
          rw [tsum_eq_sum (s := n.divisorsAntidiagonal) (fun p hp => by simp [hp])]
          exact Finset.sum_congr rfl fun p hp => by simp [hp]
        rw [hsum_eq]
        have hterm : ∀ p ∈ n.divisorsAntidiagonal,
            ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) =
            (μ p.1 : ℝ) / (n : ℝ) ^ 2 := by
          intro p hp
          have hmul_p : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hcast : ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 = (n : ℝ) ^ 2 := by
            exact_mod_cast congrArg (· ^ 2) hmul_p
          rw [mul_pow] at hcast
          rw [div_mul_div_comm, mul_one, hcast]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        have hmoeb : ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℤ) = if n = 1 then 1 else 0 := by
          rw [Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℤ))]
          exact sum_moebius_divisors n
        have hmoeb_r : ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) = if n = 1 then 1 else 0 := by
          exact_mod_cast hmoeb
        rw [hmoeb_r]
        split_ifs with h1
        · subst h1; norm_num
        · simp
    simp_rw [hfib]
    rw [tsum_ite_eq]
  rw [hz] at hmul
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hmul ⊢
  linarith

noncomputable def w (d : ℕ) : ℝ :=
  (μ d : ℝ) * (if 2 ∣ d then 1 / (2 * (d : ℝ) ^ 2) else 3 / (4 * (d : ℝ) ^ 2))

lemma summable_w : Summable w := by
  refine hasSum_zeta_two.summable.of_norm_bounded fun d => ?_
  rw [Real.norm_eq_abs]
  unfold w
  rw [abs_mul]
  have h1 := abs_moebius_le_one d
  have h2 : |if 2 ∣ d then 1 / (2 * (d : ℝ) ^ 2) else 3 / (4 * (d : ℝ) ^ 2)| ≤
      1 / (d : ℝ) ^ 2 := by
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      by_cases hd0 : (d : ℝ) = 0
      · simp [hd0]
      · have hdpos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_ne_zero hd0
        rw [div_le_div_iff₀ (by positivity) hdpos]; linarith
    · rw [abs_of_nonneg (by positivity)]
      by_cases hd0 : (d : ℝ) = 0
      · simp [hd0]
      · have hdpos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_ne_zero hd0
        rw [div_le_div_iff₀ (by positivity) hdpos]; linarith
  calc |(μ d : ℝ)| * |if 2 ∣ d then 1 / (2 * (d : ℝ) ^ 2) else 3 / (4 * (d : ℝ) ^ 2)|
      ≤ 1 * (1 / (d : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 / (d : ℝ) ^ 2 := one_mul _

lemma tsum_w_eq : (∑' d : ℕ, w d) = 5 / Real.pi ^ 2 := by
  set f : ℕ → ℝ := fun d => (μ d : ℝ) / (d : ℝ) ^ 2
  have hf : Summable f := summable_moebius_div_sq
  have hfe : Summable (fun k : ℕ => f (2 * k)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hfo : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hsplit_f : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = 6 / Real.pi ^ 2 := by
    rw [tsum_even_add_odd hfe hfo]
    exact tsum_moebius_div_sq
  have heven_rel : (∑' k : ℕ, f (2 * k)) = -(1 / 4 : ℝ) * (∑' k : ℕ, f (2 * k + 1)) := by
    have hterm : ∀ k : ℕ, f (2 * k) = if 2 ∣ k then 0 else -(1 / 4 : ℝ) * f k := by
      intro k
      by_cases h2k : 2 ∣ k
      · rw [if_pos h2k]
        rcases h2k with ⟨m, rfl⟩
        have hnsf : ¬ Squarefree (2 * (2 * m)) := by
          intro hsf
          have h22 : 2 * 2 ∣ 2 * (2 * m) := ⟨m, by ring⟩
          have hunit := Nat.isUnit_iff.mp (hsf 2 h22)
          omega
        simp [f, moebius_eq_zero_of_not_squarefree hnsf]
      · rw [if_neg h2k]
        have hcop : Nat.Coprime 2 k := by
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          exact h2k
        have hmu : μ (2 * k) = -μ k := by
          rw [isMultiplicative_moebius.map_mul_of_coprime hcop,
            moebius_apply_prime Nat.prime_two]
          ring
        simp only [f, hmu, Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
        ring
    have hfe2 : Summable (fun m : ℕ => f (2 * (2 * m))) :=
      hfe.comp_injective (fun _ _ h => by omega)
    have hfo2 : Summable (fun m : ℕ => f (2 * (2 * m + 1))) :=
      hfe.comp_injective (fun _ _ h => by omega)
    have h_even_split : (∑' k : ℕ, f (2 * k)) =
        (∑' m : ℕ, f (2 * (2 * m))) + (∑' m : ℕ, f (2 * (2 * m + 1))) :=
      (tsum_even_add_odd (f := fun k => f (2 * k)) hfe2 hfo2).symm
    rw [h_even_split]
    have hz : (∑' m : ℕ, f (2 * (2 * m))) = 0 := by
      have : ∀ m : ℕ, f (2 * (2 * m)) = 0 := fun m => by
        rw [hterm (2 * m), if_pos (dvd_mul_right 2 m)]
      simp [this]
    have ho : (∑' m : ℕ, f (2 * (2 * m + 1))) = -(1 / 4 : ℝ) * (∑' m : ℕ, f (2 * m + 1)) := by
      have : ∀ m : ℕ, f (2 * (2 * m + 1)) = -(1 / 4 : ℝ) * f (2 * m + 1) := fun m => by
        rw [hterm (2 * m + 1), if_neg (by omega)]
      simp_rw [this]
      rw [tsum_mul_left]
    rw [hz, zero_add, ho]
  have hwe : Summable (fun k : ℕ => w (2 * k)) :=
    summable_w.comp_injective (fun _ _ h => by omega)
  have hwo : Summable (fun k : ℕ => w (2 * k + 1)) :=
    summable_w.comp_injective (fun _ _ h => by omega)
  rw [← tsum_even_add_odd hwe hwo]
  have hwe_eq : (∑' k : ℕ, w (2 * k)) = (1 / 2 : ℝ) * (∑' k : ℕ, f (2 * k)) := by
    have : ∀ k : ℕ, w (2 * k) = (1 / 2 : ℝ) * f (2 * k) := fun k => by
      simp only [w, f, dvd_mul_right, ↓reduceIte]
      ring
    simp_rw [this]
    rw [tsum_mul_left]
  have hwo_eq : (∑' k : ℕ, w (2 * k + 1)) = (3 / 4 : ℝ) * (∑' k : ℕ, f (2 * k + 1)) := by
    have : ∀ k : ℕ, w (2 * k + 1) = (3 / 4 : ℝ) * f (2 * k + 1) := fun k => by
      have hnd : ¬ 2 ∣ (2 * k + 1) := by omega
      simp only [w, f, hnd, ↓reduceIte]
      ring
    simp_rw [this]
    rw [tsum_mul_left]
  rw [hwe_eq, hwo_eq, heven_rel]
  rw [heven_rel] at hsplit_f
  have hO : (∑' k : ℕ, f (2 * k + 1)) = 8 / Real.pi ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hsplit_f ⊢
    linarith
  rw [hO]
  ring

lemma tendsto_partial_w :
    Tendsto (fun D : ℕ => ∑ d ∈ Finset.Icc 1 D, w d) atTop (nhds (5 / Real.pi ^ 2)) := by
  have h1 := summable_w.hasSum.tendsto_sum_nat
  rw [tsum_w_eq] at h1
  have h2 : Tendsto (fun D : ℕ => ∑ d ∈ Finset.range (D + 1), w d) atTop (nhds (5 / Real.pi ^ 2)) :=
    h1.comp (tendsto_add_atTop_nat 1)
  refine h2.congr fun D => ?_
  rw [Finset.sum_range_succ']
  have hw0 : w 0 = 0 := by simp [w]
  rw [hw0, add_zero]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
  · intro k1 _ k2 _ h; omega
  · intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
    exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-! Part 7: Assembly of the main asymptotic theorem -/

lemma tendsto_T0_sub_T2 {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun M : ℕ => ((T0 M d : ℝ) - (T2 M d : ℝ)) / ((M : ℝ) * Real.sqrt M))
      atTop (nhds ((if 2 ∣ d then 1 / (2 * (d : ℝ) ^ 2) else 3 / (4 * (d : ℝ) ^ 2)) * (Real.pi / 9))) := by
  have hT0 : Tendsto (fun M : ℕ => (T0 M d : ℝ) / ((M : ℝ) * Real.sqrt M))
      atTop (nhds (Real.pi / (9 * 1 * (d : ℝ) * (d : ℝ)))) := by
    simpa [T0] using tendsto_L_div (p := 1) (q := d) (r := d) (by omega) hd hd
  by_cases h2d : 2 ∣ d
  · rw [if_pos h2d]
    have hT2 : Tendsto (fun M : ℕ => (T2 M d : ℝ) / ((M : ℝ) * Real.sqrt M))
        atTop (nhds (Real.pi / (9 * 2 * (d : ℝ) * (d : ℝ)))) := by
      simpa [T2, h2d] using tendsto_L_div (p := 2) (q := d) (r := d) (by omega) hd hd
    have hsub := hT0.sub hT2
    refine (hsub.congr fun M => by ring).trans ?_
    have hlim : Real.pi / (9 * 1 * (d : ℝ) * (d : ℝ)) - Real.pi / (9 * 2 * (d : ℝ) * (d : ℝ)) =
        1 / (2 * (d : ℝ) ^ 2) * (Real.pi / 9) := by ring
    rw [hlim]
  · rw [if_neg h2d]
    have hT2 : Tendsto (fun M : ℕ => (T2 M d : ℝ) / ((M : ℝ) * Real.sqrt M))
        atTop (nhds (Real.pi / (9 * 2 * (d : ℝ) * ((2 * d : ℕ) : ℝ)))) := by
      simpa [T2, h2d] using tendsto_L_div (p := 2) (q := d) (r := 2 * d) (by omega) hd (by omega)
    have hsub := hT0.sub hT2
    refine (hsub.congr fun M => by ring).trans ?_
    have hlim : Real.pi / (9 * 1 * (d : ℝ) * (d : ℝ)) -
        Real.pi / (9 * 2 * (d : ℝ) * ((2 * d : ℕ) : ℝ)) =
        3 / (4 * (d : ℝ) ^ 2) * (Real.pi / 9) := by
      push_cast; ring
    rw [hlim]

lemma tendsto_sum_hstar_nat :
    Tendsto (fun M : ℕ => (∑ N ∈ Finset.Icc 1 M, (hstar N : ℝ)) / ((M : ℝ) * Real.sqrt M))
      atTop (nhds (10 / (9 * Real.pi))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconst : (2 * Real.pi / 9) * (5 / Real.pi ^ 2) = 10 / (9 * Real.pi) := by
    field_simp [hpi.ne']
    ring
  have hD_ex : ∃ D : ℕ, 1 ≤ D ∧
      |(2 * Real.pi / 9) * (∑ d ∈ Finset.Icc 1 D, w d) - 10 / (9 * Real.pi)| < ε / 3 ∧
      2 / (D : ℝ) < ε / 6 := by
    have h1 := ((tendsto_partial_w.const_mul (2 * Real.pi / 9)).congr fun _ => rfl)
    rw [hconst] at h1
    obtain ⟨D1, hD1⟩ := Metric.tendsto_atTop.mp h1 (ε / 3) (by linarith)
    obtain ⟨D2, hD2⟩ := exists_nat_gt (12 / ε)
    set D := max (max D1 D2) 1
    refine ⟨D, le_max_right _ _, ?_, ?_⟩
    · have := hD1 D (le_trans (le_max_left _ _) (le_max_left _ _))
      simpa [Real.dist_eq] using this
    · have hDr : 12 / ε < (D : ℝ) :=
        hD2.trans_le (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
      have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      rw [div_lt_iff₀ hDpos]
      have h12 := (div_lt_iff₀ hε).mp hDr
      linarith
  obtain ⟨D, hD1, hD_w, hD_tail⟩ := hD_ex
  have hfin_lim :
      Tendsto (fun M : ℕ =>
        (2 * ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) /
          ((M : ℝ) * Real.sqrt M))
        atTop (nhds ((2 * Real.pi / 9) * ∑ d ∈ Finset.Icc 1 D, w d)) := by
    have hsum :
        Tendsto (fun M : ℕ =>
          ∑ d ∈ Finset.Icc 1 D,
            (μ d : ℝ) * (((T0 M d : ℝ) - (T2 M d : ℝ)) / ((M : ℝ) * Real.sqrt M)))
          atTop
          (nhds (∑ d ∈ Finset.Icc 1 D,
            (μ d : ℝ) * ((if 2 ∣ d then 1 / (2 * (d : ℝ) ^ 2) else 3 / (4 * (d : ℝ) ^ 2)) *
              (Real.pi / 9)))) := by
      refine tendsto_finsetSum _ fun d hd => ?_
      exact (tendsto_T0_sub_T2 (Finset.mem_Icc.mp hd).1).const_mul (μ d : ℝ)
    have hmul := hsum.const_mul (2 : ℝ)
    have heq_lim :
        2 * ∑ d ∈ Finset.Icc 1 D,
            (μ d : ℝ) * ((if 2 ∣ d then 1 / (2 * (d : ℝ) ^ 2) else 3 / (4 * (d : ℝ) ^ 2)) *
              (Real.pi / 9)) =
        (2 * Real.pi / 9) * ∑ d ∈ Finset.Icc 1 D, w d := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold w
      ring
    rw [heq_lim] at hmul
    refine hmul.congr fun M => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by ring
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by linarith)
  have hsqsq : Tendsto (fun M : ℕ => 8 / Real.sqrt (Real.sqrt (M : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.mp hsqsq (ε / 6) (by linarith)
  refine ⟨max (max M1 M2) D, fun M hM => ?_⟩
  have hMD : D ≤ M := le_trans (le_max_right _ _) hM
  have hM1' : M1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2' : M2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM_pos : 1 ≤ M := hD1.trans hMD
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hden : 0 < (M : ℝ) * Real.sqrt M := mul_pos hMr (Real.sqrt_pos.mpr hMr)
  have hS_eq :
      (∑ N ∈ Finset.Icc 1 M, (hstar N : ℝ)) =
      2 * ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ)) := by
    have h1 : (∑ N ∈ Finset.Icc 1 M, (hstar N : ℝ)) = ((∑ N ∈ Finset.Icc 1 M, hstar N : ℕ) : ℝ) := by
      push_cast; rfl
    rw [h1, sum_hstar_eq_two_mul_card_A]
    have h2 : (((A M).card : ℤ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ)) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (card_A_eq_moebius M)
      simpa using this
    push_cast
    rw [← Int.cast_natCast ((A M).card), h2]
  have hsplit :
      ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ)) =
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) +
      (∑ d ∈ Finset.Icc (D + 1) M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) := by
    have hunion : Finset.Icc 1 M = Finset.Icc 1 D ∪ Finset.Icc (D + 1) M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
  have htail_est :
      |(2 * ∑ d ∈ Finset.Icc (D + 1) M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) /
        ((M : ℝ) * Real.sqrt M)| < ε / 3 := by
    have habs_sum :
        |∑ d ∈ Finset.Icc (D + 1) M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))| ≤
        ∑ d ∈ Finset.Icc (D + 1) M, (L M 1 d d : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun d hd => ?_)
      have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hle : (T2 M d : ℝ) ≤ (T0 M d : ℝ) := by exact_mod_cast T2_le_T0 M d hd1
      have hdiff : |(T0 M d : ℝ) - (T2 M d : ℝ)| ≤ (L M 1 d d : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        unfold T0
        have : (0 : ℝ) ≤ (T2 M d : ℝ) := by positivity
        linarith
      rw [abs_mul]
      nlinarith [abs_moebius_le_one d, abs_nonneg ((T0 M d : ℝ) - (T2 M d : ℝ))]
    have htb := tail_bound hM_pos hD1
    have hM2_est : 8 / Real.sqrt (Real.sqrt (M : ℝ)) < ε / 6 := by
      have := hM2 M hM2'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rw [abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |∑ d ∈ Finset.Icc (D + 1) M, _| / ((M : ℝ) * Real.sqrt M)
        ≤ 2 * (∑ d ∈ Finset.Icc (D + 1) M, (L M 1 d d : ℝ)) / ((M : ℝ) * Real.sqrt M) := by
          exact div_le_div_of_nonneg_right (by linarith) hden.le
      _ = 2 * ((∑ d ∈ Finset.Icc (D + 1) M, (L M 1 d d : ℝ)) / ((M : ℝ) * Real.sqrt M)) := by
          ring
      _ ≤ 2 * (1 / (D : ℝ) + 4 / Real.sqrt (Real.sqrt M)) := by linarith
      _ = 2 / (D : ℝ) + 8 / Real.sqrt (Real.sqrt M) := by ring
      _ < ε / 6 + ε / 6 := by linarith
      _ = ε / 3 := by ring
  have hM1_est :
      |(2 * ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) /
        ((M : ℝ) * Real.sqrt M) - (2 * Real.pi / 9) * ∑ d ∈ Finset.Icc 1 D, w d| < ε / 3 := by
    have := hM1 M hM1'
    simpa [Real.dist_eq] using this
  rw [Real.dist_eq, hS_eq, hsplit, mul_add, add_div]
  set A1 := (2 * ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) /
      ((M : ℝ) * Real.sqrt M)
  set A2 := (2 * ∑ d ∈ Finset.Icc (D + 1) M, (μ d : ℝ) * ((T0 M d : ℝ) - (T2 M d : ℝ))) /
      ((M : ℝ) * Real.sqrt M)
  set B1 := (2 * Real.pi / 9) * ∑ d ∈ Finset.Icc 1 D, w d
  have hdecomp : A1 + A2 - 10 / (9 * Real.pi) =
      (A1 - B1) + (B1 - 10 / (9 * Real.pi)) + A2 := by ring
  rw [hdecomp]
  have h1 := abs_add_le ((A1 - B1) + (B1 - 10 / (9 * Real.pi))) A2
  have h2 := abs_add_le (A1 - B1) (B1 - 10 / (9 * Real.pi))
  linarith

lemma tendsto_sum_hstar_real :
    Tendsto
      (fun x : ℝ =>
        (∑ N ∈ Finset.Icc 1 ⌊x⌋₊, (hstar N : ℝ)) / x ^ ((3 : ℝ) / 2))
      atTop (nhds (10 / (9 * Real.pi))) := by
  have hfloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨(b : ℝ), fun x hx => Nat.le_floor hx⟩
  have h1 : Tendsto
      (fun x : ℝ =>
        (∑ N ∈ Finset.Icc 1 ⌊x⌋₊, (hstar N : ℝ)) / ((⌊x⌋₊ : ℝ) * Real.sqrt ⌊x⌋₊))
      atTop (nhds (10 / (9 * Real.pi))) :=
    tendsto_sum_hstar_nat.comp hfloor
  have hratio_base : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (nhds 1) := by
    have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlow : Tendsto (fun x : ℝ => 1 - (1 : ℝ) / x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun x : ℝ => 1 - (1 : ℝ) / x) (h := fun _ => (1 : ℝ)) hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have hsub : 1 - (1 : ℝ) / x = (x - 1) / x := by field_simp [hx0.ne']
      rw [hsub]
      exact div_le_div_of_nonneg_right hlt.le hx0.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (div_le_one (by linarith)).mpr (Nat.floor_le (by linarith))
  have hratio : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) / x) ^ ((3 : ℝ) / 2)) atTop (nhds 1) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ ((3 : ℝ) / 2)) 1 :=
      Real.continuousAt_rpow_const 1 ((3 : ℝ) / 2) (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hc.tendsto.comp hratio_base
  have hprod : Tendsto
      (fun x : ℝ =>
        ((∑ N ∈ Finset.Icc 1 ⌊x⌋₊, (hstar N : ℝ)) / ((⌊x⌋₊ : ℝ) * Real.sqrt ⌊x⌋₊)) *
        (((⌊x⌋₊ : ℝ) / x) ^ ((3 : ℝ) / 2)))
      atTop (nhds (10 / (9 * Real.pi))) := by
    simpa using h1.mul hratio
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (Nat.floor_pos.mpr hx)
  have hfl_rpow : (⌊x⌋₊ : ℝ) * Real.sqrt ⌊x⌋₊ = (⌊x⌋₊ : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hfl_pos.le (by norm_num)]
    norm_num
  rw [hfl_rpow, Real.div_rpow hfl_pos.le hx0.le]
  have hfl_ne : (⌊x⌋₊ : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hfl_pos _).ne'
  field_simp [hfl_ne]

end OMA.P_mo_239731_c3

theorem OMA.solution : type_of% @OMA.S_mo_239731_c3.main :=
  ⟨OMA.P_mo_239731_c3.formSet_finite, OMA.P_mo_239731_c3.tendsto_sum_hstar_real⟩
