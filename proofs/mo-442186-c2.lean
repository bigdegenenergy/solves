import OMAStatements.S_mo_442186_c2
import Mathlib

/-!
# Proof of mo-442186-c2 (assembled from closed reduction tree R1 -> H2.R1 -> H2.R2)

Credits:
- Statement (mo-442186-c2): @GuillaumeBAUD-coder (PR #399682)
- Reduction R1: @bigdegenenergy (PR #402137)
- Step R1.H1: @bigdegenenergy (PR #404448)
- Reduction R1.H2.R1: @bigdegenenergy (PR #404453)
- Step R1.H2.R1.H1: @bigdegenenergy (PR #406980)
- Reduction R1.H2.R1.H2.R2: @bigdegenenergy (PR #406984)
- Step R1.H2.R1.H2.R2.H1: @bigdegenenergy (PR #408785)
- Step R1.H2.R1.H2.R2.H2: @bigdegenenergy (PR #408791)
-/

section OMAWrapR1

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open scoped Quaternion TensorProduct NumberField Matrix

/-!
Reduction of `mo-442186-c2` to the Shimura curve family `ℍ[ℚ, p, -2]` (`p ≡ 13 mod 24`)

We specialize the family to `K n = ℚ` and `s n = (p n, -2)` where `p n` is a strictly increasing
sequence of primes with `p n ≡ 13 [MOD 24]` and `p j ≡ 1 [MOD p i]` for `i < j`.

For every prime `p ≡ 13 [MOD 24]`:
* `B_p = ℍ[ℚ, p, -2]` has ramification set `{2, p}` (discriminant `2p`) and splits at `∞`.
* `e : ℝ ⊗[ℚ] B_p ≃ₐ[ℝ] M₂(ℝ)` sends `i ↦ [[√p, 0], [0, -√p]]` and `j ↦ [[0, 1], [-2, 0]]`.
* `O` is the explicit maximal order `ℤ·1 ⊕ ℤ·(1+i)/2 ⊕ ℤ·j ⊕ ℤ·(j+k)/2` of reduced
  discriminant `2p`.
* `H1` (proved in `mo-442186-c2.R1.H1`) establishes all algebraic and number-theoretic
  properties: nonvanishing parameters, division algebra, unique real place, existence of `e`
  and `O`, `IsOrder`, maximality of `O`, torsion-freeness of `projectiveNormOne ℚ e O`, and
  existence of infinitely many pairwise non-isomorphic algebras `B_{p n}`.
* `H2` (the single open step) is strictly easier than `main`: it fixes `K = ℚ`, the
  concrete family `B_p = ℍ[ℚ, p, -2]`, the explicit splitting `e`, and the explicit maximal
  order `O` (with `IsOrder` and torsion-freeness given as hypotheses), asking only for a
  finite-index even-genus surface subgroup of `projectiveNormOne ℚ e O`. In fact `H = ⊤`
  and `g = 1 + (p - 1) / 12` suffice, since `e₂(2p) = e₃(2p) = 0` and Eichler's volume formula
  gives `Area(X^{2p}) = 2π (p - 1) / 6 = 2π (2g - 2)`. Verified numerically for `p = 13`
  (complete Dirichlet domain, `max cosh(d) = 5.5`, area `≈ 4π`).
-/

namespace OMA.R_mo_442186_c2_R1

/-- Algebraic and number-theoretic properties of the family `ℍ[ℚ, p, -2]` (`p ≡ 13 [MOD 24]`). -/
def H1 : Prop :=
  (∀ (p : ℕ), p.Prime → p % 24 = 13 →
    (p : ℚ) ≠ 0 ∧ (-2 : ℚ) ≠ 0 ∧
    (∀ x y : QuaternionAt ℚ ((p : ℚ), -2), x * y = 0 → x = 0 ∨ y = 0) ∧
    (∀ w : ℚ →+* ℝ, w = algebraMap ℚ ℝ) ∧
    ∃ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) ∧
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) ∧
      IsOrder ℚ ((p : ℚ), -2) O ∧
      (∀ O' : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)),
        IsOrder ℚ ((p : ℚ), -2) O' → O ≤ O' → O' = O) ∧
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x)) ∧
  (∃ p : ℕ → ℕ, (∀ n, (p n).Prime ∧ p n % 24 = 13) ∧
    ∀ i j, i ≠ j →
      ¬ Nonempty (QuaternionAt ℚ ((p i : ℚ), -2) ≃+* QuaternionAt ℚ ((p j : ℚ), -2)))

/-- Hyperbolic geometry / Shimura curve step: for every prime `p ≡ 13 [MOD 24]`,
given the explicit real splitting `e` and explicit maximal order `O` of `ℍ[ℚ, p, -2]`
whose projective norm-one group is torsion-free, that group contains a finite-index
surface subgroup of even genus `g ≥ 2` (in fact `H = ⊤` and `g = 1 + (p - 1) / 12` work). -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p % 24 = 13 →
    ∀ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) →
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) →
      IsOrder ℚ ((p : ℚ), -2) O →
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x) →
      ∃ (g : ℕ) (H : Subgroup (projectiveNormOne ℚ e O)),
        2 ≤ g ∧ Even g ∧ H.FiniteIndex ∧ Nonempty (H ≃* surfaceGroup g)

theorem main : H1 → H2 → type_of% @OMA.S_mo_442186_c2.main := by
  intro ⟨hprop, p, hp_prime, hp_noniso⟩ hsurf
  refine ⟨fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance,
    fun n => ((p n : ℚ), -2), fun _ => inferInstance, ?_, hp_noniso⟩
  intro n
  have hpr : (p n).Prime := (hp_prime n).1
  have hmod : p n % 24 = 13 := (hp_prime n).2
  obtain ⟨h1, h2, hdiv, huniq, e, O, he, hO, hord, hmax, htf⟩ := hprop (p n) hpr hmod
  refine ⟨h1, h2, hdiv, algebraMap ℚ ℝ, fun w _ => huniq w, ?_⟩
  exact ⟨e, O, hord, hmax, hsurf (p n) hpr hmod e O he hO hord htf⟩

end OMA.R_mo_442186_c2_R1
end OMAWrapR1

section OMAWrapH2R1

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open scoped Quaternion TensorProduct NumberField Matrix

/-!
Two-step sub-reduction of `mo-442186-c2.R1.H2` via the Atkin-Lehner involution `w_2 = [j]`
and combinatorial classification of 1-face orientable polygonal presentations.

* `H1` (proved in `mo-442186-c2.R1.H2.R1.H1`): Purely combinatorial classification of
  1-face orientable polygonal presentations together with the antipodal even-genus parity
  theorem (`f_E + f_V = 1 → Even g`).
* `H2` (the single open step): Strictly easier than `mo-442186-c2.R1.H2` — completely removes
  `surfaceGroup g`, `Even g`, `2 ≤ g`, Eichler's volume formula, strong approximation, and
  hyperbolic Gauss-Bonnet. It asks only to realize `projectiveNormOne ℚ e O` as an antipodally
  symmetric orientable side-pairing presentation with `f_E + f_V = 1` (the `w_2`-symmetric
  Dirichlet polygon centered at `z_0 = i / √2`). Verified numerically for `p = 13`
  (`E = 6, V = 3, f_E = 0, f_V = 1, g = 2`) and `r(w_2) = 2` for `p = 13, 37, 61`.
* `main` (proved here): Combines `H1`, `H2`, `Subsingleton (surfaceGroup 0)`, and the negative
  Pell unit `r^2 - p * s^2 = -1` (nontrivial norm-1 unit in `O`) to deduce `2 ≤ g ∧ Even g`
  and `⊤ ≃* surfaceGroup g`.
-/

namespace OMA.R_mo_442186_c2_R1_H2_R1

private lemma isSquare_of_coprime_mul_eq_sq {u v m : ℕ}
    (hcop : Nat.Coprime u v) (h : u * v = m ^ 2) : IsSquare u := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, rfl⟩
  set g := Nat.gcd u m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hu)
  obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u m
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right u m
  have hcop_um : Nat.Coprime u' m' := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg_pos
    have hu_div : u / g = u' := by rw [hu', Nat.mul_div_cancel_left _ hg_pos]
    have hm_div : m / g = m' := by rw [hm', Nat.mul_div_cancel_left _ hg_pos]
    rwa [hu_div, hm_div] at h1
  have hmul : u' * v = g * (m' * m') := by
    have h1 : g * (u' * v) = g * (g * (m' * m')) := by
      calc g * (u' * v) = (g * u') * v := by ring
        _ = u * v := by rw [← hu']
        _ = m ^ 2 := h
        _ = (g * m') * (g * m') := by rw [sq, hm']
        _ = g * (g * (m' * m')) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hdvd1 : u' ∣ g := (hcop_um.mul_right hcop_um).dvd_of_dvd_mul_right ⟨v, hmul.symm⟩
  have hcop_gv : Nat.Coprime g v := (Nat.coprime_mul_iff_left.mp (hu' ▸ hcop)).1
  have hdvd2 : g ∣ u' := hcop_gv.dvd_of_dvd_mul_right ⟨m' * m', hmul⟩
  have heq : u' = g := Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨g, by rw [hu', heq]⟩

private lemma neg_pell_prime_one_mod_four {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ r ^ 2 - (p : ℤ) * s ^ 2 = -1 := by
  have hp_pos : 0 < p := hp.pos
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hp_nsqZ : ¬ IsSquare (p : ℤ) := by
    rintro ⟨k, hk⟩
    have hk' : p = k.natAbs * k.natAbs := by
      have h1 : (p : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
        rw [← sq, Int.natAbs_sq, sq]; exact hk
      exact_mod_cast h1
    have hdvd : p ∣ k.natAbs * k.natAbs := ⟨1, by omega⟩
    have hpk : p ∣ k.natAbs := hp.dvd_mul.mp hdvd |>.elim id id
    obtain ⟨m, hm⟩ := hpk
    rw [hm] at hk'
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hk'; omega
    have h1 : p * (p * m * m) = p * 1 := by linarith
    have h2 : p * m * m = 1 := Nat.eq_of_mul_eq_mul_left hp_pos h1
    have h3 : 2 ≤ p := hp.two_le
    have h4 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hpm : 2 ≤ p * m := by nlinarith
    nlinarith
  obtain ⟨sol, _, hy0⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hp_posZ hp_nsqZ
  have hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = 1 := by
    refine ⟨sol.y.natAbs, Int.natAbs_pos.mpr (by omega), sol.x.natAbs, ?_⟩
    rw [Int.natAbs_sq sol.x, Int.natAbs_sq sol.y]
    exact sol.prop
  classical
  let y := Nat.find hex
  have hy_spec : 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = 1 := Nat.find_spec hex
  obtain ⟨hy_pos, x, hxy⟩ := hy_spec
  have hy_min : ∀ y' : ℕ, y' < y → ¬ (0 < y' ∧ ∃ x' : ℕ, (x' : ℤ) ^ 2 - (p : ℤ) * (y' : ℤ) ^ 2 = 1) :=
    fun y' hlt => Nat.find_min hex hlt
  have hx_ge1 : 1 ≤ x := by nlinarith
  have hx_nat : x ^ 2 = p * y ^ 2 + 1 := by zify; linarith
  have hx_odd : x % 2 = 1 := by
    by_contra hev
    have hx2 : x % 2 = 0 := by omega
    have h1 : (x ^ 2) % 4 = 0 := by
      have : x = 2 * (x / 2) := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2) % 4 = 0 ∨ (p * y ^ 2) % 4 = 1 := by
      have hy_mod : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hy_mod with hy0' | hy1'
      · left
        have : y = 2 * (y / 2) := by omega
        rw [this]; ring_nf; omega
      · right
        have hsq : y ^ 2 % 4 = 1 := by
          have : y = 2 * (y / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        rw [Nat.mul_mod, hmod, hsq]
    omega
  have hy_even : y % 2 = 0 := by
    by_contra hodd
    have hy1 : y % 2 = 1 := by omega
    have h1 : x ^ 2 % 2 = 1 := by
      have : x = 2 * (x / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2 + 1) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod]
      have hp2 : p % 2 = 1 := by omega
      have hy2 : y ^ 2 % 2 = 1 := by
        have : y = 2 * (y / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      rw [hp2, hy2]
    omega
  set k := (x - 1) / 2
  set m := y / 2
  have hk_eq : x = 2 * k + 1 := by omega
  have hm_eq : y = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  have hk_pos : 0 < k := by nlinarith
  have hkm : k * (k + 1) = p * m ^ 2 := by
    rw [hk_eq, hm_eq] at hx_nat
    have h4 : 4 * (k * (k + 1)) + 1 = 4 * (p * m ^ 2) + 1 := by
      have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      have h2 : p * (2 * m) ^ 2 + 1 = 4 * (p * m ^ 2) + 1 := by ring
      linarith
    omega
  have hcop : Nat.Coprime k (k + 1) := by simp
  have hp_dvd : p ∣ k ∨ p ∣ (k + 1) := hp.dvd_mul.mp ⟨m ^ 2, hkm⟩
  rcases hp_dvd with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hprod : a * (k + 1) = m ^ 2 := by
      have : p * (a * (k + 1)) = p * m ^ 2 := by rw [← hkm, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have hcop_a : Nat.Coprime a (k + 1) := by
      have : Nat.Coprime (p * a) (k + 1) := ha ▸ hcop
      exact (Nat.coprime_mul_iff_left.mp this).2
    have hsq_a : IsSquare a := isSquare_of_coprime_mul_eq_sq hcop_a hprod
    have hsq_k1 : IsSquare (k + 1) := isSquare_of_coprime_mul_eq_sq hcop_a.symm (by rw [mul_comm, hprod])
    obtain ⟨s, hs⟩ := hsq_a
    obtain ⟨r, hr⟩ := hsq_k1
    exfalso
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h; · simp at ha; omega
      exact h
    have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; simp at hs; omega)
    have hs_le_m : s ≤ m := by
      have h1 : s * s ≤ m * m := by
        have hk1 : 1 ≤ k + 1 := by omega
        calc s * s = a := hs.symm
          _ ≤ a * (k + 1) := Nat.le_mul_of_pos_right a hk1
          _ = m ^ 2 := hprod
          _ = m * m := sq m
      by_contra hgt
      have hms : m + 1 ≤ s := by omega
      have h2 : (m + 1) * (m + 1) ≤ s * s := Nat.mul_le_mul hms hms
      have h3 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega
    have hs_lt : s < y := by omega
    refine hy_min s hs_lt ⟨hs_pos, r, ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) + 1 := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k + 1)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith
  · have hprod : k * a = m ^ 2 := by
      have : p * (k * a) = p * m ^ 2 := by rw [← hkm, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have hcop_a : Nat.Coprime k a := by
      have : Nat.Coprime k (p * a) := ha ▸ hcop
      exact (Nat.coprime_mul_iff_right.mp this).2
    have hsq_k : IsSquare k := isSquare_of_coprime_mul_eq_sq hcop_a hprod
    have hsq_a : IsSquare a := isSquare_of_coprime_mul_eq_sq hcop_a.symm (by rw [mul_comm, hprod])
    obtain ⟨r, hr⟩ := hsq_k
    obtain ⟨s, hs⟩ := hsq_a
    have hr_pos : 0 < (r : ℤ) := by
      have : 0 < r := Nat.pos_of_ne_zero (by intro h; subst h; simp at hr; omega)
      exact_mod_cast this
    have hs_pos : 0 < (s : ℤ) := by
      have : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; simp at hs; rw [hs] at ha; omega)
      exact_mod_cast this
    refine ⟨(r : ℤ), (s : ℤ), hr_pos, hs_pos, ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) + 1 = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith

private lemma nontrivial_projectiveNormOne {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
    (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)))
    (he : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      e ((1 : ℝ) ⊗ₜ[ℚ] q) =
        !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
           -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p])
    (hO : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
        q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) :
    ∃ x : projectiveNormOne ℚ e O, x ≠ 1 := by
  obtain ⟨r, s, hr_pos, hs_pos, hrs⟩ := neg_pell_prime_one_mod_four hp (by omega)
  set a : ℤ := r ^ 2 + (p : ℤ) * s ^ 2
  set b : ℤ := 2 * r * s
  have hab : a ^ 2 - (p : ℤ) * b ^ 2 = 1 := by
    have h1 : a ^ 2 - (p : ℤ) * b ^ 2 = (r ^ 2 - (p : ℤ) * s ^ 2) ^ 2 := by ring
    rw [h1, hrs]; ring
  have hb_pos : 0 < b := by positivity
  let q : QuaternionAt ℚ ((p : ℚ), -2) := ⟨(a : ℚ), (b : ℚ), 0, 0⟩
  let qinv : QuaternionAt ℚ ((p : ℚ), -2) := ⟨(a : ℚ), -(b : ℚ), 0, 0⟩
  have hqO : q ∈ O := (hO q).mpr ⟨a - b, 2 * b, 0, 0, by ext <;> simp [q] <;> ring⟩
  have hqinvO : qinv ∈ O := (hO qinv).mpr ⟨a + b, -(2 * b), 0, 0, by ext <;> simp [qinv] <;> ring⟩
  have habQ : (a : ℚ) ^ 2 - (p : ℚ) * (b : ℚ) ^ 2 = 1 := by exact_mod_cast hab
  have hq_mul : q * qinv = 1 := by
    ext <;> simp [q, qinv] <;> linarith
  have hqinv_mul : qinv * q = 1 := by
    ext <;> simp [q, qinv] <;> linarith
  let uO : Oˣ := ⟨⟨q, hqO⟩, ⟨qinv, hqinvO⟩, Subtype.ext hq_mul, Subtype.ext hqinv_mul⟩
  let intoMatrices : O →+* RealMatrix :=
    e.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.includeRight :
        QuaternionAt ℚ ((p : ℚ), -2) →ₐ[ℚ] ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)).toRingHom.comp
        O.val.toRingHom)
  let U : RealMatrixˣ := Units.map intoMatrices.toMonoidHom uO
  have hU_val : (U : RealMatrix) =
      !![(a : ℝ) + (b : ℝ) * Real.sqrt p, 0; 0, (a : ℝ) - (b : ℝ) * Real.sqrt p] := by
    change e ((1 : ℝ) ⊗ₜ[ℚ] q) = _
    rw [he q]
    simp [q]
  have hU_det : U ∈ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (U : RealMatrix).det = 1
    rw [hU_val, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_zero, sub_zero]
    have hsq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
    have habR : (a : ℝ) ^ 2 - (p : ℝ) * (b : ℝ) ^ 2 = 1 := by exact_mod_cast hab
    nlinarith
  have hU_mem : QuotientGroup.mk' (Subgroup.center RealMatrixˣ) U ∈ projectiveNormOne ℚ e O := by
    refine ⟨U, ⟨⟨uO, rfl⟩, hU_det⟩, rfl⟩
  refine ⟨⟨QuotientGroup.mk' (Subgroup.center RealMatrixˣ) U, hU_mem⟩, ?_⟩
  intro h1
  have hq1 : QuotientGroup.mk' (Subgroup.center RealMatrixˣ) U = 1 := congrArg Subtype.val h1
  have hU_cent : U ∈ Subgroup.center RealMatrixˣ := (QuotientGroup.eq_one_iff U).mp hq1
  let Smat : RealMatrix := !![0, 1; 1, 0]
  have hSsq : Smat * Smat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_two]
  let S : RealMatrixˣ := ⟨Smat, Smat, hSsq, hSsq⟩
  have hcomm : (S * U : RealMatrixˣ) = U * S := Subgroup.mem_center_iff.mp hU_cent S
  have h01 : ((S * U : RealMatrixˣ) : RealMatrix) 0 1 = ((U * S : RealMatrixˣ) : RealMatrix) 0 1 := by
    rw [hcomm]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hU_val] at h01
  simp only [S, Smat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hsp : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  nlinarith

private lemma surfaceGroup_zero_subsingleton : Subsingleton (surfaceGroup 0) := by
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  have hx : x = 1 := by
    induction x using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  have hy : y = 1 := by
    induction y using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  rw [hx, hy]

/-- Combinatorial surface classification and antipodal even-genus parity. -/
def H1 : Prop :=
  ∀ (E : ℕ) (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))),
    let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
    let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
    let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (p k)
    let rels : Set (FreeGroup (Fin (2 * E))) :=
      { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (p k)) ∨
            (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
              FreeGroup.of (σ^[i.1] k)).prod) }
    (∀ k, p (p k) = k) →
    (∀ k, p k ≠ k) →
    (∀ k, p (anti k) = anti (p k)) →
    (((∃! e : Fin E, p ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
        (∀ k : Fin (2 * E), ∀ n : ℕ, σ^[n] k ≠ anti k)) ∨
      ((∀ k : Fin (2 * E), p k ≠ anti k) ∧
        (∃ k₀ : Fin (2 * E),
          (∃ n : ℕ, σ^[n] k₀ = anti k₀) ∧
          ∀ k : Fin (2 * E), (∃ n : ℕ, σ^[n] k = anti k) → ∃ m : ℕ, σ^[m] k₀ = k))) →
    ∃ g : ℕ, Even g ∧ Nonempty (PresentedGroup rels ≃* surfaceGroup g)

/-- Geometric/arithmetic step: `w_2`-symmetric Dirichlet polygon presentation of `O^1 / {±1}`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p % 24 = 13 →
    ∀ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) →
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) →
      IsOrder ℚ ((p : ℚ), -2) O →
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x) →
      ∃ (E : ℕ) (hE : 1 ≤ E) (sp : Equiv.Perm (Fin (2 * E))),
        let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
        let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
        let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (sp k)
        let rels : Set (FreeGroup (Fin (2 * E))) :=
          { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
                (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
                  FreeGroup.of (σ^[i.1] k)).prod) }
        (∀ k, sp (sp k) = k) ∧ (∀ k, sp k ≠ k) ∧ (∀ k, sp (anti k) = anti (sp k)) ∧
        (((∃! e : Fin E, sp ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
            ∀ k n, σ^[n] k ≠ anti k) ∨
          ((∀ k, sp k ≠ anti k) ∧ ∃ k₀, (∃ n, σ^[n] k₀ = anti k₀) ∧
            ∀ k, (∃ n, σ^[n] k = anti k) → ∃ m, σ^[m] k₀ = k)) ∧
        Nonempty (projectiveNormOne ℚ e O ≃* PresentedGroup rels)

theorem main : H1 → H2 → OMA.R_mo_442186_c2_R1.H2 := by
  intro h1 h2 p hp hmod e O he hO hord htf
  obtain ⟨E, hE, sp, hsp_inv, hsp_fix, hsp_anti, hone, ⟨e1⟩⟩ :=
    h2 p hp hmod e O he hO hord htf
  obtain ⟨g, hgeven, ⟨e2⟩⟩ := h1 E hE sp hsp_inv hsp_fix hsp_anti hone
  have hg2 : 2 ≤ g := by
    rcases hgeven with ⟨k, rfl⟩
    cases k with
    | zero =>
      exfalso
      haveI : Subsingleton (surfaceGroup 0) := surfaceGroup_zero_subsingleton
      obtain ⟨x₀, hx₀⟩ := nontrivial_projectiveNormOne hp hmod e O he hO
      exact hx₀ ((e1.trans e2).injective (Subsingleton.elim _ _))
    | succ m => omega
  refine ⟨g, ⊤, hg2, hgeven, inferInstance,
    ⟨(Subgroup.topEquiv.trans e1).trans e2⟩⟩

end OMA.R_mo_442186_c2_R1_H2_R1
end OMAWrapH2R1

section OMAWrapH2R2

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open OMA.R_mo_442186_c2_R1_H2_R1
open scoped Quaternion TensorProduct NumberField Matrix

/-!
Two-step sub-reduction of `mo-442186-c2.R1.H2.R1.H2` separating all quaternion arithmetic,
Minkowski cocompactness, and Eichler `r(w_2) = 2` embedding theory (`H1`, proved in
`mo-442186-c2.R1.H2.R1.H2.R2.H1`) from pure hyperbolic/Klein-disk polygon geometry (`H2`).

* `H1` (proved in this run): Realizes `projectiveNormOne ℚ e O` as a discrete, cocompact,
  torsion-free, `w_2`-invariant subgroup `Γ ≤ PSU(1, 1) ≤ PSL(2, ℂ)` with exact `w_2`
  fixed-point count `r(w_2) = 2` on `Γ \ 𝔻`.
* `H2` (single open step): Pure 2D Klein-disk Dirichlet polygon + Poincare polygon theorem
  with zero quaternion algebras, primes, maximal orders, Pell equations, Minkowski lattices,
  or Eichler embedding theory; verified numerically for `p = 13` and `p = 37`.
-/

namespace OMA.R_mo_442186_c2_R1_H2_R1_H2_R2

/-- Arithmetic + Minkowski + Eichler `r(w_2) = 2` realization in `PSU(1, 1) ≤ PSL(2, ℂ)`. -/
def H1 : Prop :=
  let SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
  let mk : SL → SL ⧸ Subgroup.center SL := QuotientGroup.mk
  let act : SL → ℂ → ℂ := fun u z => (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)
  ∀ (p : ℕ), p.Prime → p % 24 = 13 →
    ∀ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) →
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) →
      IsOrder ℚ ((p : ℚ), -2) O →
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x) →
      ∃ (Γ : Subgroup (SL ⧸ Subgroup.center SL)),
        let orb (z w : ℂ) := ∃ u : SL, mk u ∈ Γ ∧ act u z = w
        Nonempty (projectiveNormOne ℚ e O ≃* Γ) ∧
        (∀ u : SL, mk u ∈ Γ → u.1 1 0 = star (u.1 0 1) ∧ u.1 1 1 = star (u.1 0 0)) ∧
        (∀ u : SL, mk u ∈ Γ → ∃ v : SL, mk v ∈ Γ ∧
          v.1 0 0 = u.1 0 0 ∧ v.1 0 1 = -u.1 0 1 ∧ v.1 1 0 = -u.1 1 0 ∧ v.1 1 1 = u.1 1 1) ∧
        (∀ g ∈ Γ, g ≠ 1 → ¬ IsOfFinOrder g) ∧
        (∀ M : ℝ, Set.Finite { u : SL | mk u ∈ Γ ∧ Complex.normSq (u.1 0 0) ≤ M }) ∧
        (∃ R : ℝ, R < 1 ∧ ∀ z : ℂ, Complex.normSq z < 1 →
          ∃ u : SL, mk u ∈ Γ ∧ Complex.normSq (act u z) ≤ R) ∧
        (∃ z₁ : ℂ, Complex.normSq z₁ < 1 ∧ orb z₁ (-z₁) ∧ ¬ orb z₁ 0 ∧
          ∀ z : ℂ, Complex.normSq z < 1 → orb z (-z) → orb z 0 ∨ orb z z₁)

/-- Pure Klein-disk Dirichlet polygon + Poincare polygon theorem in `PSU(1, 1) ≤ PSL(2, ℂ)`. -/
def H2 : Prop :=
  let SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
  let mk : SL → SL ⧸ Subgroup.center SL := QuotientGroup.mk
  let act : SL → ℂ → ℂ := fun u z => (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)
  ∀ (Γ : Subgroup (SL ⧸ Subgroup.center SL)),
    let orb (z w : ℂ) := ∃ u : SL, mk u ∈ Γ ∧ act u z = w
    (∀ u : SL, mk u ∈ Γ → u.1 1 0 = star (u.1 0 1) ∧ u.1 1 1 = star (u.1 0 0)) →
    (∀ u : SL, mk u ∈ Γ → ∃ v : SL, mk v ∈ Γ ∧
      v.1 0 0 = u.1 0 0 ∧ v.1 0 1 = -u.1 0 1 ∧ v.1 1 0 = -u.1 1 0 ∧ v.1 1 1 = u.1 1 1) →
    (∀ g ∈ Γ, g ≠ 1 → ¬ IsOfFinOrder g) →
    (∀ M : ℝ, Set.Finite { u : SL | mk u ∈ Γ ∧ Complex.normSq (u.1 0 0) ≤ M }) →
    (∃ R : ℝ, R < 1 ∧ ∀ z : ℂ, Complex.normSq z < 1 →
      ∃ u : SL, mk u ∈ Γ ∧ Complex.normSq (act u z) ≤ R) →
    (∃ z₁ : ℂ, Complex.normSq z₁ < 1 ∧ orb z₁ (-z₁) ∧ ¬ orb z₁ 0 ∧
      ∀ z : ℂ, Complex.normSq z < 1 → orb z (-z) → orb z 0 ∨ orb z z₁) →
    ∃ (E : ℕ) (hE : 1 ≤ E) (sp : Equiv.Perm (Fin (2 * E))),
      let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (sp k)
      let rels : Set (FreeGroup (Fin (2 * E))) :=
        { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
              (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
                FreeGroup.of (σ^[i.1] k)).prod) }
      (∀ k, sp (sp k) = k) ∧ (∀ k, sp k ≠ k) ∧ (∀ k, sp (anti k) = anti (sp k)) ∧
      (((∃! e : Fin E, sp ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
          ∀ k n, σ^[n] k ≠ anti k) ∨
        ((∀ k, sp k ≠ anti k) ∧ ∃ k₀, (∃ n, σ^[n] k₀ = anti k₀) ∧
          ∀ k, (∃ n, σ^[n] k = anti k) → ∃ m, σ^[m] k₀ = k)) ∧
      Nonempty (Γ ≃* PresentedGroup rels)

theorem main : H1 → H2 → OMA.R_mo_442186_c2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hmod e O he hO hord htf
  obtain ⟨Γ, ⟨e1⟩, hsu, hw2, htfΓ, hdisc, hcocomp, hfix⟩ := h1 p hp hmod e O he hO hord htf
  obtain ⟨E, hE, sp, hsp1, hsp2, hsp3, hfv, ⟨e2⟩⟩ := h2 Γ hsu hw2 htfΓ hdisc hcocomp hfix
  exact ⟨E, hE, sp, hsp1, hsp2, hsp3, hfv, ⟨e1.trans e2⟩⟩

end OMA.R_mo_442186_c2_R1_H2_R1_H2_R2
end OMAWrapH2R2

section OMAWrapH1

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open scoped Quaternion TensorProduct NumberField Matrix

namespace OMA.P_mo_442186_c2_R1_H1

/-! Explicit splitting and maximal order -/

noncomputable def splitMat (p : ℕ) (q : QuaternionAt ℚ ((p : ℚ), -2)) : RealMatrix :=
  let s := Real.sqrt p
  !![(q.re : ℝ) + (q.imI : ℝ) * s, (q.imJ : ℝ) + (q.imK : ℝ) * s;
     -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * s, (q.re : ℝ) - (q.imI : ℝ) * s]

lemma splitMat_zero (p : ℕ) : splitMat p 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat]

lemma splitMat_one (p : ℕ) : splitMat p 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat]

lemma splitMat_add (p : ℕ) (a b : QuaternionAt ℚ ((p : ℚ), -2)) :
    splitMat p (a + b) = splitMat p a + splitMat p b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat] <;> ring

lemma splitMat_mul (p : ℕ) (a b : QuaternionAt ℚ ((p : ℚ), -2)) :
    splitMat p (a * b) = splitMat p a * splitMat p b := by
  have hs : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    push_cast
  · linear_combination -((a.imI : ℝ) * b.imI + 2 * a.imK * b.imK) * hs
  · linear_combination -((a.imI : ℝ) * b.imK - a.imK * b.imI) * hs
  · linear_combination 2 * ((a.imI : ℝ) * b.imK - a.imK * b.imI) * hs
  · linear_combination -((a.imI : ℝ) * b.imI + 2 * a.imK * b.imK) * hs

noncomputable def splitAlgHomQ (p : ℕ) : QuaternionAt ℚ ((p : ℚ), -2) →ₐ[ℚ] RealMatrix where
  toFun := splitMat p
  map_one' := splitMat_one p
  map_mul' := splitMat_mul p
  map_zero' := splitMat_zero p
  map_add' := splitMat_add p
  commutes' c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMat, Algebra.algebraMap_eq_smul_one]

noncomputable def splitFwd (p : ℕ) :
    (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) →ₐ[ℝ] RealMatrix :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ RealMatrix) (splitAlgHomQ p)
    (fun r a => by
      change algebraMap ℝ RealMatrix r * splitAlgHomQ p a =
        splitAlgHomQ p a * algebraMap ℝ RealMatrix r
      rw [Algebra.commutes])

noncomputable def splitInv (p : ℕ) :
    RealMatrix →ₗ[ℝ] (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) where
  toFun M :=
    let s := Real.sqrt p
    ((M 0 0 + M 1 1) / 2) ⊗ₜ[ℚ] (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
    ((M 0 0 - M 1 1) / (2 * s)) ⊗ₜ[ℚ] ⟨0, 1, 0, 0⟩ +
    ((2 * M 0 1 - M 1 0) / 4) ⊗ₜ[ℚ] ⟨0, 0, 1, 0⟩ +
    ((2 * M 0 1 + M 1 0) / (4 * s)) ⊗ₜ[ℚ] ⟨0, 0, 0, 1⟩
  map_add' M N := by
    simp only [Matrix.add_apply]
    have h1 : (M 0 0 + N 0 0 + (M 1 1 + N 1 1)) / 2 =
        (M 0 0 + M 1 1) / 2 + (N 0 0 + N 1 1) / 2 := by ring
    have h2 : (M 0 0 + N 0 0 - (M 1 1 + N 1 1)) / (2 * Real.sqrt p) =
        (M 0 0 - M 1 1) / (2 * Real.sqrt p) + (N 0 0 - N 1 1) / (2 * Real.sqrt p) := by ring
    have h3 : (2 * (M 0 1 + N 0 1) - (M 1 0 + N 1 0)) / 4 =
        (2 * M 0 1 - M 1 0) / 4 + (2 * N 0 1 - N 1 0) / 4 := by ring
    have h4 : (2 * (M 0 1 + N 0 1) + (M 1 0 + N 1 0)) / (4 * Real.sqrt p) =
        (2 * M 0 1 + M 1 0) / (4 * Real.sqrt p) + (2 * N 0 1 + N 1 0) / (4 * Real.sqrt p) := by ring
    rw [h1, h2, h3, h4]
    simp only [TensorProduct.add_tmul]
    abel
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add]
    have h1 : (r * M 0 0 + r * M 1 1) / 2 = r * ((M 0 0 + M 1 1) / 2) := by ring
    have h2 : (r * M 0 0 - r * M 1 1) / (2 * Real.sqrt p) =
        r * ((M 0 0 - M 1 1) / (2 * Real.sqrt p)) := by ring
    have h3 : (2 * (r * M 0 1) - r * M 1 0) / 4 = r * ((2 * M 0 1 - M 1 0) / 4) := by ring
    have h4 : (2 * (r * M 0 1) + r * M 1 0) / (4 * Real.sqrt p) =
        r * ((2 * M 0 1 + M 1 0) / (4 * Real.sqrt p)) := by ring
    rw [h1, h2, h3, h4]
    rfl

noncomputable def splitEquiv (p : ℕ) (hp : 0 < p) :
    (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix :=
  have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (splitFwd p).toLinearMap
      invFun := splitInv p
      left_inv := fun t => by
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro r q
          have hq : q = q.re • (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
              q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
            ext <;> simp
          have hfwd : (splitFwd p).toLinearMap.toFun (r ⊗ₜ[ℚ] q) = r • splitMat p q := by
            change splitFwd p (r ⊗ₜ[ℚ] q) = r • splitMat p q
            simp [splitFwd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
              splitAlgHomQ, Algebra.smul_def]
          rw [hfwd]
          have hsplit : splitInv p (r • splitMat p q) =
              (r * q.re) ⊗ₜ[ℚ] (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
              (r * q.imI) ⊗ₜ[ℚ] ⟨0, 1, 0, 0⟩ +
              (r * q.imJ) ⊗ₜ[ℚ] ⟨0, 0, 1, 0⟩ +
              (r * q.imK) ⊗ₜ[ℚ] ⟨0, 0, 0, 1⟩ := by
            simp only [splitInv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
              splitMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
            have h1 : (r * ((q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p) +
                r * ((q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p)) / 2 = r * (q.re : ℝ) := by ring
            have h2 : (r * ((q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p) -
                r * ((q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p)) / (2 * Real.sqrt p) =
                r * (q.imI : ℝ) := by field_simp [hs_ne]; ring
            have h3 : (2 * (r * ((q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p)) -
                r * (-2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p)) / 4 =
                r * (q.imJ : ℝ) := by ring
            have h4 : (2 * (r * ((q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p)) +
                r * (-2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p)) / (4 * Real.sqrt p) =
                r * (q.imK : ℝ) := by field_simp [hs_ne]; ring
            rw [h1, h2, h3, h4]
          rw [hsplit]
          have hcast (c : ℚ) (x : QuaternionAt ℚ ((p : ℚ), -2)) :
              (r * (c : ℝ)) ⊗ₜ[ℚ] x = r ⊗ₜ[ℚ] (c • x) := by
            have hsmul : c • r = r * (c : ℝ) := by
              rw [show (c • r : ℝ) = (c : ℝ) * r from Rat.smul_def c r, mul_comm]
            rw [← hsmul]
            exact TensorProduct.smul_tmul c r x
          rw [hcast, hcast, hcast, hcast]
          conv_rhs => rw [hq]
          exact (by simp only [TensorProduct.tmul_add] :
            r ⊗ₜ[ℚ] (q.re • (1 : QuaternionAt ℚ ((p : ℚ), -2))) +
            r ⊗ₜ[ℚ] (q.imI • ⟨0, 1, 0, 0⟩) +
            r ⊗ₜ[ℚ] (q.imJ • ⟨0, 0, 1, 0⟩) +
            r ⊗ₜ[ℚ] (q.imK • ⟨0, 0, 0, 1⟩) =
            r ⊗ₜ[ℚ] (q.re • (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
              q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩))
        · intro x y hx hy
          change splitInv p (splitFwd p (x + y)) = x + y
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hx hy
      right_inv := fun M => by
        ext i j
        change (splitFwd p (splitInv p M)) i j = M i j
        simp only [splitInv, LinearMap.coe_mk, AddHom.coe_mk, map_add, splitFwd,
          Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, splitAlgHomQ,
          AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          splitMat, Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs_ne] <;> ring }
    (splitFwd p).map_one'
    (splitFwd p).map_mul'

def inMaxOrder (p : ℕ) (q : QuaternionAt ℚ ((p : ℚ), -2)) : Prop :=
  ∃ c0 c1 c2 c3 : ℤ,
    q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩

noncomputable def maxOrder (p : ℕ) (hp4 : p % 4 = 1) :
    Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)) where
  carrier := {q | inMaxOrder p q}
  mul_mem' := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    let m : ℤ := (p : ℤ) / 4
    have hp : (p : ℚ) = 4 * (m : ℚ) + 1 := by
      have h : (p : ℤ) = 4 * m + 1 := by omega
      exact_mod_cast h
    refine ⟨
      a0 * b0 + m * a1 * b1 - 2 * a2 * b2 + 2 * m * a3 * b3 - 2 * a2 * b3,
      a0 * b1 + a1 * b0 + a1 * b1 + 2 * a2 * b3 - 2 * a3 * b2,
      a0 * b2 + a2 * b0 + a2 * b1 + m * a1 * b3 - m * a3 * b1,
      a0 * b3 + a1 * b2 + a1 * b3 + a3 * b0 - a2 * b1,
      ?_⟩
    ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
      push_cast <;> (try rw [hp]) <;> ring
  one_mem' := ⟨1, 0, 0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, by ext <;> simp <;> ring⟩
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> simp⟩
  algebraMap_mem' r := by
    refine ⟨Rat.ringOfIntegersEquiv r, 0, 0, 0, ?_⟩
    have hr : (r : ℚ) = ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_apply_coe r).symm
    have hmap : algebraMap (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)) r =
        algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) (r : ℚ) := rfl
    rw [hmap, hr]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-! Quadratic non-residues mod `p ≡ 13 [MOD 24]` -/

lemma not_isSquare_neg_two_mod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (-2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : p ≠ 2 := by omega
  have h4 : p % 4 = 1 := by omega
  have h8 : p % 8 = 5 := by omega
  have h_neg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one h2ne]
    exact ZMod.χ₄_nat_one_mod_four h4
  have h_two : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two h2ne, ZMod.χ₈_nat_mod_eight, h8]
    decide
  have h_neg2 : legendreSym p (-2) = -1 := by
    rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul, h_neg1, h_two]; norm_num
  intro hs
  have h0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro hc
    have hd : p ∣ 2 := by
      have : ((2 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp (by simpa using hc)
      exact (ZMod.natCast_eq_zero_iff 2 p).mp this
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have h1 : legendreSym p (-2) = 1 := (legendreSym.eq_one_iff p h0).mpr (by simpa using hs)
  omega

lemma not_isSquare_two_mod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : p ≠ 2 := by omega
  rw [ZMod.exists_sq_eq_two_iff h2ne]
  omega

lemma not_isSquare_six_mod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (6 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2ne : p ≠ 2 := by omega
  have h4 : p % 4 = 1 := by omega
  have h_two : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two h2ne, ZMod.χ₈_nat_mod_eight, show p % 8 = 5 by omega]
    decide
  have h_three : legendreSym p 3 = 1 := by
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (3 : ℕ) ≠ 2)
    have h3eq : legendreSym p 3 = legendreSym 3 (p : ℤ) := by
      simpa using hrec.symm
    rw [h3eq, legendreSym.mod 3 (p : ℤ)]
    have hmod3 : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
    rw [hmod3]; exact legendreSym.at_one 3
  have h_six : legendreSym p 6 = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by ring, legendreSym.mul, h_two, h_three]; norm_num
  intro hs
  have h0 : ((6 : ℤ) : ZMod p) ≠ 0 := by
    intro hc
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using hc)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have h1 : legendreSym p 6 = 1 := (legendreSym.eq_one_iff p h0).mpr (by simpa using hs)
  omega

lemma dvd_of_sq_add_two_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns := not_isSquare_neg_two_mod hp hmod
  have hz : (a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have hb : (b : ZMod p) = 0 := by
    by_contra hbn
    apply hns
    refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hsq : (a : ZMod p) ^ 2 = -2 * (b : ZMod p) ^ 2 := by linear_combination hz
    field_simp [hbn]
    linear_combination -hsq
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simp at hz; exact hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma dvd_of_two_sq_add_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ 2 * a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have h2 : (p : ℤ) ∣ b ^ 2 + 2 * a ^ 2 := by rwa [add_comm]
  exact (dvd_of_sq_add_two_sq hp hmod h2).symm

lemma dvd_of_two_sq_sub_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ 2 * a ^ 2 - b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns := not_isSquare_two_mod hp hmod
  have hz : 2 * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have ha : (a : ZMod p) = 0 := by
    by_contra han
    apply hns
    refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
    have hsq : (b : ZMod p) ^ 2 = 2 * (a : ZMod p) ^ 2 := by linear_combination -hz
    field_simp [han]
    linear_combination -hsq
  have hb : (b : ZMod p) = 0 := by
    rw [ha] at hz; simp at hz; exact hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma dvd_of_two_sq_sub_three_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ 2 * a ^ 2 - 3 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns := not_isSquare_six_mod hp hmod
  have hz : 2 * (a : ZMod p) ^ 2 - 3 * (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have hb : (b : ZMod p) = 0 := by
    by_contra hbn
    apply hns
    refine ⟨2 * (a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hsq : 2 * (a : ZMod p) ^ 2 = 3 * (b : ZMod p) ^ 2 := by linear_combination hz
    field_simp [hbn]
    linear_combination -2 * hsq
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simp at hz
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro hc
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hc)
      have := Nat.le_of_dvd (by norm_num) this; omega
    exact hz.resolve_left h2ne
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

/-! Helper for clearing rational denominators -/

lemma rat_mul_den_eq (q : ℚ) (k : ℕ) :
    ((q.num * (k : ℤ) : ℤ) : ℚ) = ((q.den * k : ℕ) : ℚ) * q := by
  push_cast
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h : (q.num : ℚ) = (q.den : ℚ) * q := by
    have hdiv := Rat.num_div_den q
    calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by field_simp [hd]
      _ = q * (q.den : ℚ) := by rw [hdiv]
      _ = (q.den : ℚ) * q := mul_comm _ _
  rw [h]; ring

/-! Reduced norm and division algebra property -/

def qnorm (p : ℕ) (x : QuaternionAt ℚ ((p : ℚ), -2)) : ℚ :=
  x.re ^ 2 - (p : ℚ) * x.imI ^ 2 + 2 * x.imJ ^ 2 - 2 * (p : ℚ) * x.imK ^ 2

lemma qnorm_mul (p : ℕ) (x y : QuaternionAt ℚ ((p : ℚ), -2)) :
    qnorm p (x * y) = qnorm p x * qnorm p y := by
  simp only [qnorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

lemma qnorm_char_eq (p : ℕ) (x : QuaternionAt ℚ ((p : ℚ), -2)) :
    x * x - (2 * x.re) • x + (qnorm p x) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) = 0 := by
  ext <;> simp [qnorm] <;> ring

lemma det_splitMat (p : ℕ) (x : QuaternionAt ℚ ((p : ℚ), -2)) :
    (splitMat p x).det = (qnorm p x : ℝ) := by
  have hs : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  simp only [splitMat, Matrix.det_fin_two_of, qnorm]
  push_cast
  linear_combination -((x.imI : ℝ) ^ 2 + 2 * x.imK ^ 2) * hs

lemma no_zero_int_norm {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∀ n : ℕ, ∀ a b c d : ℤ,
      a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
      a ^ 2 - (p : ℤ) * b ^ 2 + 2 * c ^ 2 - 2 * (p : ℤ) * d ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c d hn heq
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · exact h0
    have h1 : (p : ℤ) ∣ a ^ 2 + 2 * c ^ 2 := ⟨b ^ 2 + 2 * d ^ 2, by linarith⟩
    obtain ⟨⟨a', rfl⟩, ⟨c', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : (p : ℤ) * a' ^ 2 - b ^ 2 + 2 * (p : ℤ) * c' ^ 2 - 2 * d ^ 2 = 0 := by
      have hfac : (p : ℤ) * ((p : ℤ) * a' ^ 2 - b ^ 2 + 2 * (p : ℤ) * c' ^ 2 - 2 * d ^ 2) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hfac).resolve_left hp_ne
    have h2 : (p : ℤ) ∣ b ^ 2 + 2 * d ^ 2 := ⟨a' ^ 2 + 2 * c' ^ 2, by linarith⟩
    obtain ⟨⟨b', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : a' ^ 2 - (p : ℤ) * b' ^ 2 + 2 * c' ^ 2 - 2 * (p : ℤ) * d' ^ 2 = 0 := by
      have hfac : (p : ℤ) * (a' ^ 2 - (p : ℤ) * b' ^ 2 + 2 * c' ^ 2 - 2 * (p : ℤ) * d' ^ 2) = 0 := by
        linear_combination heq1
      exact (mul_eq_zero.mp hfac).resolve_left hp_ne
    have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < n := by
      rw [← hn]
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs := by
        by_contra hc; push Not at hc
        have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩
        exact h0 ⟨by ring, by ring, by ring, by ring⟩
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ hlt a' b' c' d' rfl heq2
    exact ⟨by ring, by ring, by ring, by ring⟩

lemma qnorm_eq_zero_iff {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (x : QuaternionAt ℚ ((p : ℚ), -2)) : qnorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    let D : ℕ := x.re.den * x.imI.den * x.imJ.den * x.imK.den
    have hD : (D : ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero x.re.den_nz x.imI.den_nz) x.imJ.den_nz) x.imK.den_nz
    let a : ℤ := x.re.num * (x.imI.den * x.imJ.den * x.imK.den : ℕ)
    let b : ℤ := x.imI.num * (x.re.den * x.imJ.den * x.imK.den : ℕ)
    let c : ℤ := x.imJ.num * (x.re.den * x.imI.den * x.imK.den : ℕ)
    let d : ℤ := x.imK.num * (x.re.den * x.imI.den * x.imJ.den : ℕ)
    have ha : (a : ℚ) = (D : ℚ) * x.re := by
      have := rat_mul_den_eq x.re (x.imI.den * x.imJ.den * x.imK.den)
      simpa [a, D, mul_assoc] using this
    have hb : (b : ℚ) = (D : ℚ) * x.imI := by
      have := rat_mul_den_eq x.imI (x.re.den * x.imJ.den * x.imK.den)
      simpa [b, D, mul_assoc, mul_left_comm, mul_comm] using this
    have hc : (c : ℚ) = (D : ℚ) * x.imJ := by
      have := rat_mul_den_eq x.imJ (x.re.den * x.imI.den * x.imK.den)
      simpa [c, D, mul_assoc, mul_left_comm, mul_comm] using this
    have hd : (d : ℚ) = (D : ℚ) * x.imK := by
      have := rat_mul_den_eq x.imK (x.re.den * x.imI.den * x.imJ.den)
      simpa [d, D, mul_assoc, mul_left_comm, mul_comm] using this
    have heqQ : ((a ^ 2 - (p : ℤ) * b ^ 2 + 2 * c ^ 2 - 2 * (p : ℤ) * d ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast; rw [ha, hb, hc, hd]
      have : ((D : ℚ) * x.re) ^ 2 - (p : ℚ) * ((D : ℚ) * x.imI) ^ 2 +
          2 * ((D : ℚ) * x.imJ) ^ 2 - 2 * (p : ℚ) * ((D : ℚ) * x.imK) ^ 2 =
          (D : ℚ) ^ 2 * qnorm p x := by simp [qnorm]; ring
      rw [this, h, mul_zero]
    have heqZ : a ^ 2 - (p : ℤ) * b ^ 2 + 2 * c ^ 2 - 2 * (p : ℤ) * d ^ 2 = 0 := by
      exact_mod_cast heqQ
    obtain ⟨ha0, hb0, hc0, hd0⟩ := no_zero_int_norm hp hmod _ a b c d rfl heqZ
    ext
    · exact (mul_eq_zero.mp (by rw [← ha, ha0]; simp)).resolve_left hD
    · exact (mul_eq_zero.mp (by rw [← hb, hb0]; simp)).resolve_left hD
    · exact (mul_eq_zero.mp (by rw [← hc, hc0]; simp)).resolve_left hD
    · exact (mul_eq_zero.mp (by rw [← hd, hd0]; simp)).resolve_left hD
  · rintro rfl; simp [qnorm]

lemma mul_eq_zero_imp {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (x y : QuaternionAt ℚ ((p : ℚ), -2)) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hq : qnorm p x * qnorm p y = 0 := by
    rw [← qnorm_mul, h, (qnorm_eq_zero_iff hp hmod 0).mpr rfl]
  rcases mul_eq_zero.mp hq with hx | hy
  · left; exact (qnorm_eq_zero_iff hp hmod x).mp hx
  · right; exact (qnorm_eq_zero_iff hp hmod y).mp hy

/-! `IsOrder` and maximality of `maxOrder p hp4` -/

lemma isOrder_maxOrder (p : ℕ) (hp4 : p % 4 = 1) :
    IsOrder ℚ ((p : ℚ), -2) (maxOrder p hp4) := by
  constructor
  · let f : (Fin 4 → 𝓞 ℚ) →ₗ[𝓞 ℚ] maxOrder p hp4 :=
      { toFun := fun c =>
          let c0 := Rat.ringOfIntegersEquiv (c 0)
          let c1 := Rat.ringOfIntegersEquiv (c 1)
          let c2 := Rat.ringOfIntegersEquiv (c 2)
          let c3 := Rat.ringOfIntegersEquiv (c 3)
          ⟨⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩,
            show inMaxOrder p _ from ⟨c0, c1, c2, c3, rfl⟩⟩
        map_add' := fun a b => by
          ext <;> simp <;> ring
        map_smul' := fun r a => by
          apply Subtype.ext
          have h0 : (Rat.ringOfIntegersEquiv (r * a 0) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 0) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          have h1 : (Rat.ringOfIntegersEquiv (r * a 1) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 1) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          have h2 : (Rat.ringOfIntegersEquiv (r * a 2) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 2) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          have h3 : (Rat.ringOfIntegersEquiv (r * a 3) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 3) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          ext
          · change (Rat.ringOfIntegersEquiv (r * a 0) : ℚ) + (Rat.ringOfIntegersEquiv (r * a 1) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 0) : ℚ) + (Rat.ringOfIntegersEquiv (a 1) : ℚ) / 2)
            rw [h0, h1]; ring
          · change (Rat.ringOfIntegersEquiv (r * a 1) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 1) : ℚ) / 2)
            rw [h1]; ring
          · change (Rat.ringOfIntegersEquiv (r * a 2) : ℚ) + (Rat.ringOfIntegersEquiv (r * a 3) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 2) : ℚ) + (Rat.ringOfIntegersEquiv (a 3) : ℚ) / 2)
            rw [h2, h3]; ring
          · change (Rat.ringOfIntegersEquiv (r * a 3) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 3) : ℚ) / 2)
            rw [h3]; ring }
    have hf : Function.Surjective f := by
      rintro ⟨q, hq⟩
      obtain ⟨c0, c1, c2, c3, rfl⟩ := show inMaxOrder p q from hq
      refine ⟨![Rat.ringOfIntegersEquiv.symm c0, Rat.ringOfIntegersEquiv.symm c1,
                Rat.ringOfIntegersEquiv.symm c2, Rat.ringOfIntegersEquiv.symm c3], ?_⟩
      ext <;> simp [f]
    exact Module.Finite.of_surjective f hf
  · rw [eq_top_iff]
    intro q _
    have he0 : (1 : QuaternionAt ℚ ((p : ℚ), -2)) ∈ Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (maxOrder p hp4).one_mem
    have he1 : (⟨1 / 2, 1 / 2, 0, 0⟩ : QuaternionAt ℚ ((p : ℚ), -2)) ∈
        Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (show inMaxOrder p _ from ⟨0, 1, 0, 0, by ext <;> simp⟩)
    have he2 : (⟨0, 0, 1, 0⟩ : QuaternionAt ℚ ((p : ℚ), -2)) ∈
        Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (show inMaxOrder p _ from ⟨0, 0, 1, 0, by ext <;> simp⟩)
    have he3 : (⟨0, 0, 1 / 2, 1 / 2⟩ : QuaternionAt ℚ ((p : ℚ), -2)) ∈
        Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (show inMaxOrder p _ from ⟨0, 0, 0, 1, by ext <;> simp⟩)
    have hq : q = (q.re - q.imI) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
        (2 * q.imI) • ⟨1 / 2, 1 / 2, 0, 0⟩ +
        (q.imJ - q.imK) • ⟨0, 0, 1, 0⟩ +
        (2 * q.imK) • ⟨0, 0, 1 / 2, 1 / 2⟩ := by
      ext <;> simp <;> ring
    rw [hq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2)) (Submodule.smul_mem _ _ he3)

lemma integral_trace_norm_int {p : ℕ}
    (y : QuaternionAt ℚ ((p : ℚ), -2))
    (hy : IsIntegral ℤ y) :
    (∃ t : ℤ, 2 * y.re = (t : ℚ)) ∧ (∃ n : ℤ, qnorm p y = (n : ℚ)) := by
  -- Use complex roots of X^2 - 2*y.re*X + qnorm p y: every root is integral over ℤ!
  have hrat_int : ∀ (q : ℚ), (∃ f : Polynomial ℤ, f.Monic ∧ Polynomial.eval₂ (Int.castRingHom ℚ) q f = 0) →
      ∃ z : ℤ, q = (z : ℚ) := by
    intro q ⟨f, hmon, hev⟩
    have hq : IsIntegral ℤ q := ⟨f, hmon, hev⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨z, by simpa using hz.symm⟩
  by_cases hscal : y = algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) y.re
  · have hq : ∃ f : Polynomial ℤ, f.Monic ∧ Polynomial.eval₂ (Int.castRingHom ℚ) y.re f = 0 := by
      obtain ⟨f, hmon, hev⟩ := hy
      refine ⟨f, hmon, ?_⟩
      have h1 : Polynomial.eval₂ (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2)))
          (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) y.re) f = 0 := by
        rw [← hscal]; exact hev
      have hcomp : (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2))) =
          (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2))).comp (Int.castRingHom ℚ) := by
        apply RingHom.ext; intro n; simp
      rw [hcomp, ← Polynomial.hom_eval₂] at h1
      have h3 := congrArg QuaternionAlgebra.re h1
      have halg : ∀ q : ℚ, (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) q).re = q := fun q => by
        simp [Algebra.algebraMap_eq_smul_one]
      simpa only [halg, QuaternionAlgebra.re_zero] using h3
    obtain ⟨z, hz⟩ := hrat_int y.re hq
    refine ⟨⟨2 * z, ?_⟩, ⟨z ^ 2, ?_⟩⟩
    · rw [hz]; push_cast; ring
    · have hy0 : y.imI = 0 ∧ y.imJ = 0 ∧ y.imK = 0 := by
        rw [hscal]; simp [Algebra.algebraMap_eq_smul_one]
      simp only [qnorm, hy0.1, hy0.2.1, hy0.2.2, hz]; push_cast; ring
  · open Polynomial in
    let g : Polynomial ℚ := X ^ 2 - C (2 * y.re) * X + C (qnorm p y)
    have hg_mon : g.Monic := by
      have hg_eq : g = X ^ 2 + (C (qnorm p y) - C (2 * y.re) * X) := by simp only [g]; ring
      rw [hg_eq]
      apply monic_X_pow_add
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · compute_degree!
      · compute_degree!
    have hg_deg : g.natDegree = 2 := by
      have hg_eq : g = X ^ 2 + (C (qnorm p y) - C (2 * y.re) * X) := by simp only [g]; ring
      rw [hg_eq, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · calc (C (qnorm p y) - C (2 * y.re) * X).natDegree
            ≤ max (C (qnorm p y)).natDegree (C (2 * y.re) * X).natDegree := natDegree_sub_le _ _
          _ ≤ 1 := max_le (by simp) (by compute_degree!)
          _ < (X ^ 2 : Polynomial ℚ).natDegree := by simp
    have hg_eval : aeval y g = 0 := by
      simp only [g, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      have h := qnorm_char_eq p y
      rw [sq, ← map_mul (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)))]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.smul_mul_assoc, one_mul]
      exact h
    have hdiv : minpoly ℚ y ∣ g := minpoly.dvd ℚ y hg_eval
    have hmin_mon : (minpoly ℚ y).Monic := minpoly.monic hy.tower_top
    have hmin_deg_le : (minpoly ℚ y).natDegree ≤ 2 := by
      rw [← hg_deg]; exact natDegree_le_of_dvd hdiv hg_mon.ne_zero
    have hmin_deg_pos : 0 < (minpoly ℚ y).natDegree := minpoly.natDegree_pos hy.tower_top
    have hmin_deg_ne_one : (minpoly ℚ y).natDegree ≠ 1 := by
      intro hd1
      have hlin := eq_X_add_C_of_natDegree_le_one hd1.le
      have hc1 : (minpoly ℚ y).coeff 1 = 1 := by rw [← hd1]; exact hmin_mon.leadingCoeff
      rw [hc1, map_one, one_mul] at hlin
      have hev := minpoly.aeval ℚ y
      rw [hlin, map_add, aeval_X, aeval_C] at hev
      have hy_eq : y = algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) (-(minpoly ℚ y).coeff 0) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left hev
      have hre : y.re = -(minpoly ℚ y).coeff 0 := by
        have := congrArg QuaternionAlgebra.re hy_eq
        simpa [Algebra.algebraMap_eq_smul_one] using this
      exact hscal (hre ▸ hy_eq)
    have hmin_deg : (minpoly ℚ y).natDegree = 2 := by omega
    have hmin_eq : minpoly ℚ y = g :=
      eq_of_monic_of_associated hmin_mon hg_mon
        (by
          obtain ⟨q, hq⟩ := hdiv
          have hqd : q.natDegree = 0 := by
            have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hg_mon.ne_zero hq
            have := congrArg natDegree hq
            rw [natDegree_mul hmin_mon.ne_zero hqne, hmin_deg, hg_deg] at this
            omega
          rw [eq_C_of_natDegree_eq_zero hqd] at hq
          have hq1 : q.coeff 0 = 1 := by
            have := congrArg leadingCoeff hq
            rw [hg_mon.leadingCoeff, leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul,
              leadingCoeff_C] at this
            exact this.symm
          rw [hq1, map_one, mul_one] at hq
          exact hq ▸ Associated.refl _)
    -- Now g = minpoly ℚ y divides f.map (Int.castRingHom ℚ) for a monic f ∈ ℤ[X]!
    obtain ⟨f, hf_mon, hf_ev⟩ := hy
    have hg_dvd_f : g ∣ f.map (Int.castRingHom ℚ) := by
      rw [← hmin_eq]
      apply minpoly.dvd ℚ y
      change Polynomial.eval₂ (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2))) y
        (f.map (Int.castRingHom ℚ)) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2))).comp (Int.castRingHom ℚ) =
          algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2)) := by
        apply RingHom.ext; intro k; simp
      rw [hcomp]; exact hf_ev
    -- Every complex root of g is integral over ℤ; by Vieta, 2*y.re and qnorm p y are integral over ℤ!
    let gC : Polynomial ℂ := g.map (algebraMap ℚ ℂ)
    have hgC_mon : gC.Monic := hg_mon.map _
    have hgC_deg : gC.natDegree = 2 := by rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hg_deg]
    have hgC_dvd : gC ∣ f.map (Int.castRingHom ℂ) := by
      have h := Polynomial.map_dvd (algebraMap ℚ ℂ) hg_dvd_f
      rw [Polynomial.map_map] at h
      have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
        apply RingHom.ext; intro k; simp
      rwa [hc] at h
    have hsplit : gC.Splits := IsAlgClosed.splits gC
    have hprod := hsplit.eq_prod_roots_of_monic hgC_mon
    have hroots_card : gC.roots.card = 2 := by
      rw [← hsplit.natDegree_eq_card_roots, hgC_deg]
    obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hroots_card
    have hgC_eq : gC = X ^ 2 - C ((2 * y.re : ℚ) : ℂ) * X + C ((qnorm p y : ℚ) : ℂ) := by
      simp only [gC, g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C]
      rfl
    have hgC_fac : gC = (X - C α) * (X - C β) := by
      rw [hprod, hroots]
      change (({α, β} : Multiset ℂ).map (fun x => X - C x)).prod = (X - C α) * (X - C β)
      simp
    have hmul : α * β = ((qnorm p y : ℚ) : ℂ) := by
      have h0 := congrArg (eval 0) (hgC_fac.symm.trans hgC_eq)
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
      linear_combination h0
    have hsum : α + β = ((2 * y.re : ℚ) : ℂ) := by
      have h1 := congrArg (eval 1) (hgC_fac.symm.trans hgC_eq)
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h1
      linear_combination hmul - h1
    have hint_root : ∀ z : ℂ, z ∈ gC.roots → IsIntegral ℤ z := by
      intro z hz
      have hz0 : gC.eval z = 0 := (mem_roots hgC_mon.ne_zero).mp hz
      obtain ⟨q, hq⟩ := hgC_dvd
      refine ⟨f, hf_mon, ?_⟩
      have hf0 : (f.map (Int.castRingHom ℂ)).eval z = 0 := by
        rw [hq, eval_mul, hz0, zero_mul]
      rwa [Polynomial.eval_map] at hf0
    have hα : IsIntegral ℤ α := hint_root α (by rw [hroots]; simp)
    have hβ : IsIntegral ℤ β := hint_root β (by rw [hroots]; simp)
    have h_tC : IsIntegral ℤ ((2 * y.re : ℚ) : ℂ) := hsum ▸ hα.add hβ
    have h_nC : IsIntegral ℤ ((qnorm p y : ℚ) : ℂ) := hmul ▸ hα.mul hβ
    have pull : ∀ q : ℚ, IsIntegral ℤ ((q : ℚ) : ℂ) → ∃ z : ℤ, q = (z : ℚ) := by
      intro q ⟨r, hr_mon, hr_ev⟩
      apply hrat_int q ⟨r, hr_mon, ?_⟩
      apply (algebraMap ℚ ℂ).injective
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext k; simp
      rw [map_zero, Polynomial.hom_eval₂, hcomp]
      exact hr_ev
    exact ⟨pull _ h_tC, pull _ h_nC⟩

lemma isMaximal_maxOrder {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) (hp4 : p % 4 = 1) :
    ∀ O' : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)),
      IsOrder ℚ ((p : ℚ), -2) O' → maxOrder p hp4 ≤ O' → O' = maxOrder p hp4 := by
  intro O' hord hle
  apply le_antisymm _ hle
  intro x hx
  have hint : ∀ y ∈ O', IsIntegral ℤ y := by
    intro y hy
    have := hord.1
    have hiy : IsIntegral (𝓞 ℚ) (⟨y, hy⟩ : O') := Algebra.IsIntegral.isIntegral (⟨y, hy⟩ : O')
    obtain ⟨f, hf_mon, hf_ev⟩ := hiy
    let fZ : Polynomial ℤ := f.map Rat.ringOfIntegersEquiv.toRingHom
    refine ⟨fZ, hf_mon.map _, ?_⟩
    have h1 : Polynomial.eval₂ (algebraMap (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))) y f = 0 := by
      have h := congrArg O'.val.toRingHom hf_ev
      rw [map_zero, Polynomial.hom_eval₂] at h
      exact h
    change Polynomial.eval₂ (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2))) y
      (f.map Rat.ringOfIntegersEquiv.toRingHom) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2))).comp
        Rat.ringOfIntegersEquiv.toRingHom =
        algebraMap (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)) := by
      apply RingHom.ext; intro r
      have hr : ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ r :=
        Rat.ringOfIntegersEquiv_apply_coe r
      rw [RingHom.comp_apply]
      have hcast : ((Rat.ringOfIntegersEquiv r : ℤ) : QuaternionAt ℚ ((p : ℚ), -2)) =
          algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) := by
        ext <;> simp [Algebra.algebraMap_eq_smul_one]
      change ((Rat.ringOfIntegersEquiv r : ℤ) : QuaternionAt ℚ ((p : ℚ), -2)) =
        algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) (algebraMap (𝓞 ℚ) ℚ r)
      rw [hcast, hr]
    rw [hcomp]; exact h1
  let e1 : QuaternionAt ℚ ((p : ℚ), -2) := ⟨1 / 2, 1 / 2, 0, 0⟩
  let e2 : QuaternionAt ℚ ((p : ℚ), -2) := ⟨0, 0, 1, 0⟩
  let e3 : QuaternionAt ℚ ((p : ℚ), -2) := ⟨0, 0, 1 / 2, 1 / 2⟩
  have he1 : e1 ∈ O' := hle (show inMaxOrder p e1 from ⟨0, 1, 0, 0, by ext <;> simp [e1]⟩)
  have he2 : e2 ∈ O' := hle (show inMaxOrder p e2 from ⟨0, 0, 1, 0, by ext <;> simp [e2]⟩)
  have he3 : e3 ∈ O' := hle (show inMaxOrder p e3 from ⟨0, 0, 0, 1, by ext <;> simp [e3]⟩)
  obtain ⟨⟨T0, hT0⟩, ⟨N0, hN0⟩⟩ := integral_trace_norm_int x (hint x hx)
  obtain ⟨⟨T1, hT1⟩, _⟩ := integral_trace_norm_int (x * e1) (hint _ (O'.mul_mem hx he1))
  obtain ⟨⟨T2, hT2⟩, _⟩ := integral_trace_norm_int (x * e2) (hint _ (O'.mul_mem hx he2))
  obtain ⟨⟨T3, hT3⟩, _⟩ := integral_trace_norm_int (x * e3) (hint _ (O'.mul_mem hx he3))
  let m : ℤ := (p : ℤ) / 4
  have hpZ : (p : ℤ) = 4 * m + 1 := by omega
  have hpQ : (p : ℚ) = 4 * (m : ℚ) + 1 := by exact_mod_cast hpZ
  let c0 : ℚ := x.re - x.imI
  let c1 : ℚ := 2 * x.imI
  let c2 : ℚ := x.imJ - x.imK
  let c3 : ℚ := 2 * x.imK
  have hT0' : 2 * c0 + c1 = (T0 : ℚ) := by simp [c0, c1]; linarith
  have hT1' : c0 + (2 * (m : ℚ) + 1) * c1 = (T1 : ℚ) := by
    simp only [e1, QuaternionAlgebra.re_mul] at hT1
    simp only [c0, c1]; linear_combination hT1 - x.imI * hpQ
  have hT2' : -4 * c2 - 2 * c3 = (T2 : ℚ) := by
    simp only [e2, QuaternionAlgebra.re_mul] at hT2
    simp only [c2, c3]; linarith
  have hT3' : -2 * c2 + 4 * (m : ℚ) * c3 = (T3 : ℚ) := by
    simp only [e3, QuaternionAlgebra.re_mul] at hT3
    simp only [c2, c3]; linear_combination hT3 - 2 * x.imK * hpQ
  let u0 : ℤ := (2 * m + 1) * T0 - T1
  let u1 : ℤ := 2 * T1 - T0
  let u2 : ℤ := -2 * m * T2 - T3
  let u3 : ℤ := 2 * T3 - T2
  have hu0 : (p : ℚ) * c0 = (u0 : ℚ) := by
    simp only [u0]; push_cast; rw [hpQ]; linear_combination (2 * (m : ℚ) + 1) * hT0' - hT1'
  have hu1 : (p : ℚ) * c1 = (u1 : ℚ) := by
    simp only [u1]; push_cast; rw [hpQ]; linear_combination 2 * hT1' - hT0'
  have hu2 : 2 * (p : ℚ) * c2 = (u2 : ℚ) := by
    simp only [u2]; push_cast; rw [hpQ]; linear_combination -2 * (m : ℚ) * hT2' - hT3'
  have hu3 : 2 * (p : ℚ) * c3 = (u3 : ℚ) := by
    simp only [u3]; push_cast; rw [hpQ]; linear_combination 2 * hT3' - hT2'
  have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnormZ : 2 * (2 * u0 + u1) ^ 2 - 2 * (p : ℤ) * u1 ^ 2 +
      (2 * u2 + u3) ^ 2 - (p : ℤ) * u3 ^ 2 = 8 * (p : ℤ) ^ 2 * N0 := by
    have hQ : ((2 * (2 * u0 + u1) ^ 2 - 2 * (p : ℤ) * u1 ^ 2 +
        (2 * u2 + u3) ^ 2 - (p : ℤ) * u3 ^ 2 : ℤ) : ℚ) = ((8 * (p : ℤ) ^ 2 * N0 : ℤ) : ℚ) := by
      push_cast
      rw [← hu0, ← hu1, ← hu2, ← hu3, ← hN0]
      simp only [qnorm, c0, c1, c2, c3]; ring
    exact_mod_cast hQ
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdvd1 : (p : ℤ) ∣ 2 * (2 * u0 + u1) ^ 2 + (2 * u2 + u3) ^ 2 :=
    ⟨2 * u1 ^ 2 + u3 ^ 2 + 8 * (p : ℤ) * N0, by linear_combination hnormZ⟩
  obtain ⟨⟨v0, hv0⟩, ⟨v2, hv2⟩⟩ := dvd_of_two_sq_add_sq hp hmod hdvd1
  have hnormZ2 : 2 * (p : ℤ) * v0 ^ 2 - 2 * u1 ^ 2 + (p : ℤ) * v2 ^ 2 - u3 ^ 2 =
      8 * (p : ℤ) * N0 := by
    have hfac : (p : ℤ) * (2 * (p : ℤ) * v0 ^ 2 - 2 * u1 ^ 2 + (p : ℤ) * v2 ^ 2 - u3 ^ 2 -
        8 * (p : ℤ) * N0) = 0 := by
      rw [hv0, hv2] at hnormZ; linear_combination hnormZ
    have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
    linarith
  have hdvd2 : (p : ℤ) ∣ 2 * u1 ^ 2 + u3 ^ 2 :=
    ⟨2 * v0 ^ 2 + v2 ^ 2 - 8 * N0, by linear_combination -hnormZ2⟩
  obtain ⟨⟨a1, ha1⟩, ⟨w3, hw3⟩⟩ := dvd_of_two_sq_add_sq hp hmod hdvd2
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr (by
        intro h
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h
        omega))
  obtain ⟨a0, ha0⟩ := hcop.dvd_of_dvd_mul_left (⟨v0 - a1, by linear_combination hv0 - ha1⟩ : (p : ℤ) ∣ 2 * u0)
  obtain ⟨w2, hw2⟩ := hcop.dvd_of_dvd_mul_left (⟨v2 - w3, by linear_combination hv2 - hw3⟩ : (p : ℤ) ∣ 2 * u2)
  have hc0 : c0 = (a0 : ℚ) := mul_left_cancel₀ hpQ_ne (by rw [hu0, ha0]; push_cast; ring)
  have hc1 : c1 = (a1 : ℚ) := mul_left_cancel₀ hpQ_ne (by rw [hu1, ha1]; push_cast; ring)
  have hc2 : c2 = (w2 : ℚ) / 2 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hpQ_ne) (by rw [hu2, hw2]; push_cast; ring)
  have hc3 : c3 = (w3 : ℚ) / 2 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hpQ_ne) (by rw [hu3, hw3]; push_cast; ring)
  have hnorm_half : w2 ^ 2 + w2 * w3 - m * w3 ^ 2 =
      2 * (N0 - (a0 ^ 2 + a0 * a1 - m * a1 ^ 2)) := by
    have hQ : ((w2 ^ 2 + w2 * w3 - m * w3 ^ 2 : ℤ) : ℚ) =
        ((2 * (N0 - (a0 ^ 2 + a0 * a1 - m * a1 ^ 2)) : ℤ) : ℚ) := by
      push_cast; rw [← hN0]
      simp only [c0, c1, c2, c3] at hc0 hc1 hc2 hc3
      have hre : x.re = (a0 : ℚ) + (a1 : ℚ) / 2 := by linarith
      have himI : x.imI = (a1 : ℚ) / 2 := by linarith
      have himJ : x.imJ = (w2 : ℚ) / 2 + (w3 : ℚ) / 4 := by linarith
      have himK : x.imK = (w3 : ℚ) / 4 := by linarith
      simp only [qnorm]; rw [hre, himI, himJ, himK, hpQ]; ring
    exact_mod_cast hQ
  have hm_odd : m % 2 = 1 := by omega
  have heven : 2 ∣ w2 ∧ 2 ∣ w3 := by
    have hmod2 : (w2 : ZMod 2) ^ 2 + (w2 : ZMod 2) * (w3 : ZMod 2) -
        (m : ZMod 2) * (w3 : ZMod 2) ^ 2 = 0 := by
      have hdvd : (2 : ℤ) ∣ w2 ^ 2 + w2 * w3 - m * w3 ^ 2 := ⟨_, hnorm_half⟩
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    have hm2 : (m : ZMod 2) = 1 := by
      have : (m : ZMod 2) = ((m % 2 : ℤ) : ZMod 2) := by
        simpa using (ZMod.intCast_mod m 2).symm
      rw [this, hm_odd]; simp
    rw [hm2] at hmod2
    have hpair : ∀ (a b : ZMod 2), a ^ 2 + a * b - 1 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨h20, h30⟩ := hpair (w2 : ZMod 2) (w3 : ZMod 2) hmod2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd w2 2).mp h20,
           (ZMod.intCast_zmod_eq_zero_iff_dvd w3 2).mp h30⟩
  obtain ⟨⟨a2, rfl⟩, ⟨a3, rfl⟩⟩ := heven
  show inMaxOrder p x
  refine ⟨a0, a1, a2, a3, ?_⟩
  ext
  · simp only [c0, c1] at hc0 hc1; linarith
  · simp only [c1] at hc1; linarith
  · simp only [c2, c3] at hc2 hc3; push_cast at hc2 hc3; linarith
  · simp only [c3] at hc3; push_cast at hc3; linarith

/-! Torsion-freeness of `projectiveNormOne` -/

lemma no_int_sol_trace0 {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∀ n : ℕ, ∀ y z w d : ℤ,
      d.natAbs = n → 0 < d →
      2 * z ^ 2 - d ^ 2 = (p : ℤ) * (y ^ 2 + 2 * w ^ 2) → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z w d hn hd heq
    have h1 : (p : ℤ) ∣ 2 * z ^ 2 - d ^ 2 := ⟨y ^ 2 + 2 * w ^ 2, heq⟩
    obtain ⟨⟨z', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_two_sq_sub_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : (p : ℤ) * (2 * z' ^ 2 - d' ^ 2) = y ^ 2 + 2 * w ^ 2 := by
      have hfac : (p : ℤ) * ((p : ℤ) * (2 * z' ^ 2 - d' ^ 2) - (y ^ 2 + 2 * w ^ 2)) = 0 := by
        linear_combination heq
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have h2 : (p : ℤ) ∣ y ^ 2 + 2 * w ^ 2 := ⟨2 * z' ^ 2 - d' ^ 2, heq1.symm⟩
    obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : 2 * z' ^ 2 - d' ^ 2 = (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) := by
      have hfac : (p : ℤ) * ((2 * z' ^ 2 - d' ^ 2) - (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2)) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have hd' : 0 < d' := by
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      nlinarith
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'.ne'
      nlinarith
    exact ih _ hlt y' z' w' d' rfl hd' heq2

lemma no_int_sol_trace1 {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∀ n : ℕ, ∀ y z w d : ℤ,
      d.natAbs = n → 0 < d →
      2 * z ^ 2 - 3 * d ^ 2 = (p : ℤ) * (y ^ 2 + 2 * w ^ 2) → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z w d hn hd heq
    have h1 : (p : ℤ) ∣ 2 * z ^ 2 - 3 * d ^ 2 := ⟨y ^ 2 + 2 * w ^ 2, heq⟩
    obtain ⟨⟨z', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_two_sq_sub_three_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : (p : ℤ) * (2 * z' ^ 2 - 3 * d' ^ 2) = y ^ 2 + 2 * w ^ 2 := by
      have hfac : (p : ℤ) * ((p : ℤ) * (2 * z' ^ 2 - 3 * d' ^ 2) - (y ^ 2 + 2 * w ^ 2)) = 0 := by
        linear_combination heq
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have h2 : (p : ℤ) ∣ y ^ 2 + 2 * w ^ 2 := ⟨2 * z' ^ 2 - 3 * d' ^ 2, heq1.symm⟩
    obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : 2 * z' ^ 2 - 3 * d' ^ 2 = (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) := by
      have hfac : (p : ℤ) * ((2 * z' ^ 2 - 3 * d' ^ 2) - (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2)) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have hd' : 0 < d' := by
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      nlinarith
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'.ne'
      nlinarith
    exact ih _ hlt y' z' w' d' rfl hd' heq2

lemma torsion_free_proj {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (hpos : 0 < p) (hp4 : p % 4 = 1)
    (x : projectiveNormOne ℚ (splitEquiv p hpos) (maxOrder p hp4))
    (hne : x ≠ 1) : ¬ IsOfFinOrder x := by
  intro hfin
  obtain ⟨k, hkpos, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨u, ⟨⟨q_sub, hu⟩, hdet⟩, hxmk⟩ := x.2
  let q : QuaternionAt ℚ ((p : ℚ), -2) := q_sub.val.1
  have hqmem : inMaxOrder p q := q_sub.val.2
  have hu_mat : (u : RealMatrix) = splitMat p q := by
    have h1 := congrArg Units.val hu.symm
    simpa [splitEquiv, splitFwd, splitAlgHomQ, Algebra.TensorProduct.lift_tmul,
      Algebra.ofId_apply] using h1
  have hdet_one : (u : RealMatrix).det = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det u = 1 := hdet
    exact congrArg Units.val h1
  have hqnorm : qnorm p q = 1 := by
    have h1 : (splitMat p q).det = 1 := by rw [← hu_mat]; exact hdet_one
    rw [det_splitMat] at h1
    exact_mod_cast h1
  have hqk_cent : (u ^ k) ∈ Subgroup.center RealMatrixˣ := by
    rw [← QuotientGroup.eq_one_iff]
    have h1 : QuotientGroup.mk' (Subgroup.center RealMatrixˣ) (u ^ k) =
        (QuotientGroup.mk' (Subgroup.center RealMatrixˣ) u) ^ k := map_pow _ _ _
    change QuotientGroup.mk' (Subgroup.center RealMatrixˣ) (u ^ k) = 1
    rw [h1, hxmk]
    exact congrArg Subtype.val hxk
  have hu_ne_cent : u ∉ Subgroup.center RealMatrixˣ := by
    intro hc
    apply hne
    apply Subtype.ext
    change x.1 = 1
    rw [← hxmk, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff u).mpr hc
  have hu_pow_scalar : ∃ r : ℝ, (u ^ k : RealMatrixˣ).val = r • (1 : RealMatrix) := by
    have hcomm : ∀ v : RealMatrixˣ, (u ^ k : RealMatrixˣ) * v = v * (u ^ k : RealMatrixˣ) :=
      fun v => (Subgroup.mem_center_iff.mp hqk_cent v).symm
    let M : RealMatrix := (u ^ k : RealMatrixˣ).val
    refine ⟨M 0 0, ?_⟩
    have hE1 : !![(1 : ℝ), 1; 0, 1] * !![(1 : ℝ), -1; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hE2 : !![(1 : ℝ), -1; 0, 1] * !![(1 : ℝ), 1; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hD1 : !![(2 : ℝ), 0; 0, 1] * !![(1/2 : ℝ), 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hD2 : !![(1/2 : ℝ), 0; 0, 1] * !![(2 : ℝ), 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hcE := congrArg Units.val (hcomm ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], hE1, hE2⟩)
    have hcD := congrArg Units.val (hcomm ⟨!![2, 0; 0, 1], !![1/2, 0; 0, 1], hD1, hD2⟩)
    have h01 : M 0 1 = 0 := by
      have h := congrFun (congrFun hcD 0) 1
      change (M * !![(2 : ℝ), 0; 0, 1]) 0 1 = (!![(2 : ℝ), 0; 0, 1] * M) 0 1 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h; linarith
    have h10 : M 1 0 = 0 := by
      have h := congrFun (congrFun hcD 1) 0
      change (M * !![(2 : ℝ), 0; 0, 1]) 1 0 = (!![(2 : ℝ), 0; 0, 1] * M) 1 0 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h; linarith
    have h11 : M 1 1 = M 0 0 := by
      have h := congrFun (congrFun hcE 0) 1
      change (M * !![(1 : ℝ), 1; 0, 1]) 0 1 = (!![(1 : ℝ), 1; 0, 1] * M) 0 1 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h01] at h; linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h01, h10, h11]
  obtain ⟨r, hr⟩ := hu_pow_scalar
  have hr2 : r ^ 2 = 1 := by
    have hd : (u ^ k : RealMatrixˣ).val.det = 1 := by
      rw [Units.val_pow_eq_pow_val, Matrix.det_pow, hdet_one, one_pow]
    rw [hr, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
    exact hd
  have hq2k : q ^ (2 * k) = 1 := by
    have hmat : splitMat p (q ^ (2 * k)) = 1 := by
      have h1 : (u ^ k : RealMatrixˣ).val ^ 2 = 1 := by
        rw [hr, smul_pow, one_pow, hr2, one_smul]
      rw [← h1]
      have hm : splitMat p (q ^ (2 * k)) = (splitMat p q) ^ (2 * k) :=
        map_pow (splitAlgHomQ p) q (2 * k)
      rw [hm, ← hu_mat, Units.val_pow_eq_pow_val, mul_comm 2 k, pow_mul]
    have hinj_mat : Function.Injective (splitMat p) := by
      intro a b hab
      have h1 : (1 : ℝ) ⊗ₜ[ℚ] a = (1 : ℝ) ⊗ₜ[ℚ] b := (splitEquiv p hpos).injective (by
        simpa [splitEquiv, splitFwd, splitAlgHomQ, Algebra.TensorProduct.lift_tmul,
          Algebra.ofId_apply] using hab)
      have h2 := congrArg (fun z : ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2) =>
        splitInv p (splitFwd p z)) h1
      -- Easier: check coordinates directly using splitMat!
      have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
      have h00 := congrFun (congrFun hab 0) 0
      have h11 := congrFun (congrFun hab 1) 1
      have h01 := congrFun (congrFun hab 0) 1
      have h10 := congrFun (congrFun hab 1) 0
      simp only [splitMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h11 h01 h10
      ext
      · exact_mod_cast (by linarith : (a.re : ℝ) = (b.re : ℝ))
      · exact_mod_cast (mul_right_cancel₀ hs_ne (by linarith : (a.imI : ℝ) * Real.sqrt p = (b.imI : ℝ) * Real.sqrt p))
      · exact_mod_cast (by linarith : (a.imJ : ℝ) = (b.imJ : ℝ))
      · exact_mod_cast (mul_right_cancel₀ hs_ne (by linarith : (a.imK : ℝ) * Real.sqrt p = (b.imK : ℝ) * Real.sqrt p))
    exact hinj_mat (by rw [hmat, splitMat_one])
  have hq_ne_pm1 : q ≠ 1 ∧ q ≠ -1 := by
    constructor
    · intro hq1; apply hu_ne_cent
      have h1 : (u : RealMatrix) = 1 := by rw [hu_mat, hq1, splitMat_one]
      rw [Subgroup.mem_center_iff]; intro v; ext i j
      simp [h1]
    · intro hqm1; apply hu_ne_cent
      have h1 : (u : RealMatrix) = -1 := by
        rw [hu_mat, hqm1]
        ext i j; fin_cases i <;> fin_cases j <;> simp [splitMat]
      rw [Subgroup.mem_center_iff]; intro v; ext i j
      simp [h1]
  obtain ⟨c0, c1, c2, c3, hq_form⟩ := show inMaxOrder p q from hqmem
  let t : ℤ := 2 * c0 + c1
  have ht_eq : 2 * q.re = (t : ℚ) := by
    have hqre : q.re = (c0 : ℚ) + (c1 : ℚ) / 2 := congrArg QuaternionAlgebra.re hq_form
    rw [hqre]; simp only [t]; push_cast; ring
  have hdisc_neg : t ^ 2 < 4 := by
    by_contra hge; push Not at hge
    have hcases : t = 2 ∨ t = -2 ∨ 3 ≤ t ∨ t ≤ -3 := by
      by_cases h1 : 0 ≤ t
      · have h2 : 2 ≤ t := by nlinarith
        omega
      · have h2 : t ≤ -2 := by nlinarith
        omega
    rcases hcases with ht2 | htm2 | ht3 | htm3
    · have hsq : (q - 1) * (q - 1) = 0 := by
        have hch := qnorm_char_eq p q
        rw [hqnorm, ht_eq, ht2] at hch
        have h0 : q * q - (2 : ℚ) • q + (1 : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) = 0 := by
          simpa using hch
        have he : (q - 1) * (q - 1) = q * q - (2 : ℚ) • q + (1 : ℚ) • 1 := by
          ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        rw [he, h0]
      rcases mul_eq_zero_imp hp hmod _ _ hsq with h | h <;> exact hq_ne_pm1.1 (sub_eq_zero.mp h)
    · have hsq : (q + 1) * (q + 1) = 0 := by
        have hch := qnorm_char_eq p q
        rw [hqnorm, ht_eq, htm2] at hch
        have h0 : q * q - (-2 : ℚ) • q + (1 : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) = 0 := by
          simpa using hch
        have he : (q + 1) * (q + 1) = q * q - (-2 : ℚ) • q + (1 : ℚ) • 1 := by
          ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        rw [he, h0]
      rcases mul_eq_zero_imp hp hmod _ _ hsq with h | h <;>
        exact hq_ne_pm1.2 (eq_neg_of_add_eq_zero_left h)
    · have hch : q * q = (t : ℚ) • q - 1 := by
        have h := qnorm_char_eq p q
        rw [hqnorm, ht_eq] at h
        have h' : q * q - (t : ℚ) • q + 1 = 0 := by simpa using h
        exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h']; abel))
      have hcheb : ∀ m : ℕ, 1 ≤ m → ∃ a b : ℤ,
          q ^ m = (a : ℚ) • q - (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) ∧ b < a ∧ 0 ≤ b := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨1, 0, by simp, by omega, by omega⟩
          · obtain ⟨a, b, hqm, hba, hb0⟩ := ih (by omega)
            refine ⟨t * a - b, a, ?_, by nlinarith, by omega⟩
            rw [pow_succ, hqm, sub_mul, Algebra.smul_mul_assoc, hch, Algebra.smul_mul_assoc, one_mul]
            ext <;> simp <;> ring
      obtain ⟨a, b, hqm, hba, hb0⟩ := hcheb (2 * k) (by omega)
      rw [hq2k] at hqm
      have ha_pos : 0 < a := by omega
      have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hq_rat : q = ((b + 1 : ℤ) / (a : ℚ)) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) := by
        have h1 : (a : ℚ) • q = ((b + 1 : ℤ) : ℚ) • 1 := by
          have := congrArg (fun z => z + (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2))) hqm
          rw [sub_add_cancel] at this
          rw [← this]; push_cast; rw [add_smul, one_smul, add_comm]
        have h2 := congrArg (fun z => (a : ℚ)⁻¹ • z) h1
        simpa [smul_smul, inv_mul_cancel₀ ha_ne, div_eq_inv_mul] using h2
      have himI : q.imI = 0 := by rw [hq_rat]; simp
      have himJ : q.imJ = 0 := by rw [hq_rat]; simp
      have himK : q.imK = 0 := by rw [hq_rat]; simp
      have hre1 : q.re ^ 2 = 1 := by simpa [qnorm, himI, himJ, himK] using hqnorm
      rcases sq_eq_one_iff.mp hre1 with hr1 | hr1
      · exact hq_ne_pm1.1 (by ext <;> simp [hr1, himI, himJ, himK])
      · exact hq_ne_pm1.2 (by ext <;> simp [hr1, himI, himJ, himK])
    · let q' := -q
      have hq'norm : qnorm p q' = 1 := by simp [q', qnorm]; exact hqnorm
      have ht'_eq : 2 * q'.re = ((-t : ℤ) : ℚ) := by simp [q']; linarith
      have hch : q' * q' = ((-t : ℤ) : ℚ) • q' - 1 := by
        have h := qnorm_char_eq p q'
        rw [hq'norm, ht'_eq] at h
        have h' : q' * q' - ((-t : ℤ) : ℚ) • q' + 1 = 0 := by simpa using h
        exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h']; abel))
      have hcheb : ∀ m : ℕ, 1 ≤ m → ∃ a b : ℤ,
          q' ^ m = (a : ℚ) • q' - (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) ∧ b < a ∧ 0 ≤ b := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨1, 0, by simp, by omega, by omega⟩
          · obtain ⟨a, b, hqm, hba, hb0⟩ := ih (by omega)
            refine ⟨(-t) * a - b, a, ?_, by nlinarith, by omega⟩
            rw [pow_succ, hqm, sub_mul, Algebra.smul_mul_assoc, hch, Algebra.smul_mul_assoc, one_mul]
            ext <;> simp <;> ring
      obtain ⟨a, b, hqm, hba, hb0⟩ := hcheb (2 * k) (by omega)
      have hq'2k : q' ^ (2 * k) = 1 := by simp [q', Even.neg_pow (even_two_mul k), hq2k]
      rw [hq'2k] at hqm
      have ha_pos : 0 < a := by omega
      have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hq_rat : q' = ((b + 1 : ℤ) / (a : ℚ)) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) := by
        have h1 : (a : ℚ) • q' = ((b + 1 : ℤ) : ℚ) • 1 := by
          have := congrArg (fun z => z + (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2))) hqm
          rw [sub_add_cancel] at this
          rw [← this]; push_cast; rw [add_smul, one_smul, add_comm]
        have h2 := congrArg (fun z => (a : ℚ)⁻¹ • z) h1
        simpa [smul_smul, inv_mul_cancel₀ ha_ne, div_eq_inv_mul] using h2
      have himI : q'.imI = 0 := by rw [hq_rat]; simp
      have himJ : q'.imJ = 0 := by rw [hq_rat]; simp
      have himK : q'.imK = 0 := by rw [hq_rat]; simp
      have hre1 : q'.re ^ 2 = 1 := by simpa [qnorm, himI, himJ, himK] using hq'norm
      rcases sq_eq_one_iff.mp hre1 with hr1 | hr1
      · exact hq_ne_pm1.2 (by ext <;> simp [q'] at hr1 himI himJ himK ⊢ <;> linarith)
      · exact hq_ne_pm1.1 (by ext <;> simp [q'] at hr1 himI himJ himK ⊢ <;> linarith)
  have ht_cases : t = 0 ∨ t = 1 ∨ t = -1 := by
    have hlo : -2 < t := by nlinarith
    have hhi : t < 2 := by nlinarith
    omega
  let D : ℕ := q.imI.den * q.imJ.den * q.imK.den
  have hDpos : (0 : ℤ) < D := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos q.imI.pos q.imJ.pos) q.imK.pos
  let Y : ℤ := q.imI.num * (q.imJ.den * q.imK.den : ℕ)
  let Z : ℤ := q.imJ.num * (q.imI.den * q.imK.den : ℕ)
  let W : ℤ := q.imK.num * (q.imI.den * q.imJ.den : ℕ)
  have hY : (Y : ℚ) = (D : ℚ) * q.imI := by
    have := rat_mul_den_eq q.imI (q.imJ.den * q.imK.den); simpa [Y, D, mul_assoc] using this
  have hZ : (Z : ℚ) = (D : ℚ) * q.imJ := by
    have := rat_mul_den_eq q.imJ (q.imI.den * q.imK.den)
    simpa [Z, D, mul_assoc, mul_left_comm, mul_comm] using this
  have hW : (W : ℚ) = (D : ℚ) * q.imK := by
    have := rat_mul_den_eq q.imK (q.imI.den * q.imJ.den)
    simpa [W, D, mul_assoc, mul_left_comm, mul_comm] using this
  rcases ht_cases with ht0 | ht1 | htm1
  · have hre : q.re = 0 := by rw [ht0] at ht_eq; norm_num at ht_eq; linarith
    have heq : 2 * Z ^ 2 - (D : ℤ) ^ 2 = (p : ℤ) * (Y ^ 2 + 2 * W ^ 2) := by
      have hQ : ((2 * Z ^ 2 - (D : ℤ) ^ 2 : ℤ) : ℚ) = (((p : ℤ) * (Y ^ 2 + 2 * W ^ 2) : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => (D : ℚ) ^ 2 * a) hqnorm
        rw [qnorm, hre] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_trace0 hp hmod _ Y Z W D rfl hDpos heq
  · have hre : q.re = 1 / 2 := by rw [ht1] at ht_eq; norm_num at ht_eq; linarith
    have heq : 2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 = (p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) := by
      have hQ : ((2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 : ℤ) : ℚ) =
          (((p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => 4 * (D : ℚ) ^ 2 * a) hqnorm
        rw [qnorm, hre] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_trace1 hp hmod _ (2 * Y) (2 * Z) (2 * W) D rfl hDpos heq
  · have hre : q.re = -1 / 2 := by rw [htm1] at ht_eq; norm_num at ht_eq; linarith
    have heq : 2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 = (p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) := by
      have hQ : ((2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 : ℤ) : ℚ) =
          (((p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => 4 * (D : ℚ) ^ 2 * a) hqnorm
        rw [qnorm, hre] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_trace1 hp hmod _ (2 * Y) (2 * Z) (2 * W) D rfl hDpos heq

/-! Pairwise non-isomorphic Dirichlet sequence -/

lemma no_int_sol_sqrt_q {p q : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (hq : q ≡ 1 [MOD p]) :
    ∀ n : ℕ, ∀ y z w d : ℤ,
      d.natAbs = n → 0 < d →
      (p : ℤ) * (y ^ 2 + 2 * w ^ 2) = 2 * z ^ 2 + (q : ℤ) * d ^ 2 → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z w d hn hd heq
    have hq_mod : (p : ℤ) ∣ (q : ℤ) - 1 := by
      have h1 : q % p = 1 := by
        have hp1 : 1 < p := by omega
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp1] using hq
      have hdiv : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) + 1 := by
        have hn : q = p * (q / p) + 1 := by rw [← h1]; exact (Nat.div_add_mod q p).symm
        exact_mod_cast hn
      exact ⟨((q / p : ℕ) : ℤ), by linarith⟩
    have h1 : (p : ℤ) ∣ 2 * z ^ 2 + d ^ 2 := by
      obtain ⟨k, hk⟩ := hq_mod
      refine ⟨y ^ 2 + 2 * w ^ 2 - k * d ^ 2, ?_⟩
      linear_combination -heq - d ^ 2 * hk
    obtain ⟨⟨z', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_two_sq_add_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : y ^ 2 + 2 * w ^ 2 = (p : ℤ) * (2 * z' ^ 2 + (q : ℤ) * d' ^ 2) := by
      have hfac : (p : ℤ) * ((y ^ 2 + 2 * w ^ 2) - (p : ℤ) * (2 * z' ^ 2 + (q : ℤ) * d' ^ 2)) = 0 := by
        linear_combination heq
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have h2 : (p : ℤ) ∣ y ^ 2 + 2 * w ^ 2 := ⟨2 * z' ^ 2 + (q : ℤ) * d' ^ 2, heq1⟩
    obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) = 2 * z' ^ 2 + (q : ℤ) * d' ^ 2 := by
      have hfac : (p : ℤ) * ((p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) - (2 * z' ^ 2 + (q : ℤ) * d' ^ 2)) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have hd' : 0 < d' := by
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      nlinarith
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'.ne'
      nlinarith
    exact ih _ hlt y' z' w' d' rfl hd' heq2

lemma noniso_of_mod_one {p q : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (hq : q.Prime) (hqp : q ≡ 1 [MOD p]) :
    ¬ Nonempty (QuaternionAt ℚ ((p : ℚ), -2) ≃+* QuaternionAt ℚ ((q : ℚ), -2)) := by
  rintro ⟨φ⟩
  let x : QuaternionAt ℚ ((p : ℚ), -2) := φ.symm ⟨0, 1, 0, 0⟩
  have hx2 : x * x = (q : QuaternionAt ℚ ((p : ℚ), -2)) := by
    have hi : (⟨0, 1, 0, 0⟩ : QuaternionAt ℚ ((q : ℚ), -2)) * ⟨0, 1, 0, 0⟩ =
        (q : QuaternionAt ℚ ((q : ℚ), -2)) := by
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast,
        QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast,
        QuaternionAlgebra.imK_natCast] <;> ring
    rw [show x * x = φ.symm (⟨0, 1, 0, 0⟩ * ⟨0, 1, 0, 0⟩) from (map_mul φ.symm _ _).symm, hi]
    exact map_natCast φ.symm q
  have hre : x.re ^ 2 + (p : ℚ) * x.imI ^ 2 - 2 * x.imJ ^ 2 + 2 * (p : ℚ) * x.imK ^ 2 = (q : ℚ) := by
    have h := congrArg QuaternionAlgebra.re hx2
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_natCast] at h; linarith
  have hI : 2 * x.re * x.imI = 0 := by
    have h := congrArg QuaternionAlgebra.imI hx2
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_natCast] at h; linarith
  have hJ : 2 * x.re * x.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hx2
    simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_natCast] at h; linarith
  have hK : 2 * x.re * x.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imK hx2
    simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_natCast] at h; linarith
  by_cases hr : x.re = 0
  · let D : ℕ := x.imI.den * x.imJ.den * x.imK.den
    have hDpos : (0 : ℤ) < D := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos x.imI.pos x.imJ.pos) x.imK.pos
    let Y : ℤ := x.imI.num * (x.imJ.den * x.imK.den : ℕ)
    let Z : ℤ := x.imJ.num * (x.imI.den * x.imK.den : ℕ)
    let W : ℤ := x.imK.num * (x.imI.den * x.imJ.den : ℕ)
    have hY : (Y : ℚ) = (D : ℚ) * x.imI := by
      have h := rat_mul_den_eq x.imI (x.imJ.den * x.imK.den)
      simp only [Y, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
      linear_combination h
    have hZ : (Z : ℚ) = (D : ℚ) * x.imJ := by
      have h := rat_mul_den_eq x.imJ (x.imI.den * x.imK.den)
      simp only [Z, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
      linear_combination h
    have hW : (W : ℚ) = (D : ℚ) * x.imK := by
      have h := rat_mul_den_eq x.imK (x.imI.den * x.imJ.den)
      simp only [W, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
      linear_combination h
    have heq : (p : ℤ) * (Y ^ 2 + 2 * W ^ 2) = 2 * Z ^ 2 + (q : ℤ) * (D : ℤ) ^ 2 := by
      have hQ : (((p : ℤ) * (Y ^ 2 + 2 * W ^ 2) : ℤ) : ℚ) =
          ((2 * Z ^ 2 + (q : ℤ) * (D : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => (D : ℚ) ^ 2 * a) hre
        rw [hr] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_sqrt_q hp hmod hqp _ Y Z W D rfl hDpos heq
  · have h2r : 2 * x.re ≠ 0 := mul_ne_zero (by norm_num) hr
    have hi0 : x.imI = 0 := (mul_eq_zero.mp hI).resolve_left h2r
    have hj0 : x.imJ = 0 := (mul_eq_zero.mp hJ).resolve_left h2r
    have hk0 : x.imK = 0 := (mul_eq_zero.mp hK).resolve_left h2r
    have hsq : x.re ^ 2 = (q : ℚ) := by simpa [hi0, hj0, hk0] using hre
    have hnat : (x.re.num.natAbs) ^ 2 = q * (x.re.den) ^ 2 := by
      have hQ : (x.re.num : ℚ) ^ 2 = (q : ℚ) * (x.re.den : ℚ) ^ 2 := by
        have h1 : (x.re.num : ℚ) = (x.re.den : ℚ) * x.re := by
          simpa using rat_mul_den_eq x.re 1
        rw [h1]; linear_combination (x.re.den : ℚ) ^ 2 * hsq
      have hZ : x.re.num ^ 2 = (q : ℤ) * (x.re.den : ℤ) ^ 2 := by exact_mod_cast hQ
      have hN := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hN
    obtain ⟨m, hm⟩ := hq.dvd_of_dvd_pow ⟨x.re.den ^ 2, hnat⟩
    have hred : x.re.den ^ 2 = q * m ^ 2 := by
      rw [hm] at hnat
      have : q * (x.re.den ^ 2) = q * (q * m ^ 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    have hdm : q ∣ x.re.den := hq.dvd_of_dvd_pow ⟨m ^ 2, hred⟩
    have hgcd : q ∣ Nat.gcd x.re.num.natAbs x.re.den := Nat.dvd_gcd ⟨m, hm⟩ hdm
    rw [x.re.reduced] at hgcd
    exact hq.not_dvd_one hgcd

lemma crt_list (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q % 24 = 13) :
    ∃ a : ℕ, a ≡ 13 [MOD 24] ∧ ∀ q ∈ L, a ≡ 1 [MOD q] := by
  induction L with
  | nil => exact ⟨13, rfl, by simp⟩
  | cons q qs ih =>
    obtain ⟨hq, hqmod⟩ := hL q (by simp)
    obtain ⟨a, ha24, haqs⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem q hr))
    let M : ℕ := 24 * qs.prod
    have hcop_q_24 : Nat.Coprime q 24 := by
      have hc2 : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hc3 : Nat.Coprime q 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
      exact (hc2.pow_right 3).mul_right hc3
    by_cases hmem : q ∈ qs
    · refine ⟨a, ha24, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact haqs r hmem
      · exact haqs r hrs
    · have hcop_q_prod : Nat.Coprime q qs.prod := by
        rw [Nat.coprime_list_prod_right_iff]
        intro r hr
        obtain ⟨hrp, _⟩ := hL r (List.mem_cons_of_mem q hr)
        exact (Nat.coprime_primes hq hrp).mpr (fun heq => hmem (heq ▸ hr))
      have hcop : Nat.Coprime M q := (hcop_q_24.mul_right hcop_q_prod).symm
      let crt := Nat.chineseRemainder hcop a 1
      refine ⟨crt.val, crt.property.1.of_dvd ⟨qs.prod, rfl⟩ |>.trans ha24, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact crt.property.2
      · have hdvd : r ∣ M := (List.dvd_prod hrs).trans ⟨24, by simp [M, mul_comm]⟩
        exact (crt.property.1.of_dvd hdvd).trans (haqs r hrs)

lemma exists_next_prime (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q % 24 = 13) :
    ∃ r : ℕ, r.Prime ∧ r % 24 = 13 ∧ ∀ q ∈ L, r ≡ 1 [MOD q] := by
  obtain ⟨a, ha24, haqs⟩ := crt_list L hL
  let M : ℕ := 24 * L.prod
  have hM : M ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact List.prod_ne_zero (fun h0 => by obtain ⟨hp, _⟩ := hL 0 h0; exact hp.ne_zero rfl)
  have hcop : Nat.Coprime a M := by
    apply Nat.Coprime.mul_right
    · have h13 : a % 24 = 13 := by simpa [Nat.ModEq] using ha24
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h13]
      decide
    · rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      have hq13 := (hL q hq).2
      have h1 : a % q = 1 := by
        have hq1 := Nat.mod_eq_of_lt (show 1 < q by omega)
        have h := haqs q hq
        rw [Nat.ModEq, hq1] at h; exact h
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h1]
      simp
  obtain ⟨r, _, hrp, hrmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hM hcop
  refine ⟨r, hrp, ?_, ?_⟩
  · exact (hrmod.of_dvd ⟨L.prod, rfl⟩).trans ha24
  · intro q hq
    exact (hrmod.of_dvd ((List.dvd_prod hq).trans ⟨24, by simp [M, mul_comm]⟩)).trans (haqs q hq)

lemma exists_inf_noniso_seq :
    ∃ p : ℕ → ℕ, (∀ n, (p n).Prime ∧ p n % 24 = 13) ∧
      ∀ i j, i ≠ j →
        ¬ Nonempty (QuaternionAt ℚ ((p i : ℚ), -2) ≃+* QuaternionAt ℚ ((p j : ℚ), -2)) := by
  let step : (L : List ℕ) → List ℕ := fun L =>
    if hL : ∀ q ∈ L, q.Prime ∧ q % 24 = 13 then
      L ++ [Classical.choose (exists_next_prime L hL)]
    else L
  let seq : ℕ → List ℕ := fun n => Nat.rec [] (fun _ L => step L) n
  have hinv : ∀ n : ℕ, (seq n).length = n ∧
      (∀ q ∈ seq n, q.Prime ∧ q % 24 = 13) ∧
      (seq n).Pairwise (fun a b => b ≡ 1 [MOD a]) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, by simp [seq], List.Pairwise.nil⟩
    | succ n ih =>
      obtain ⟨hlen, hprime, hpw⟩ := ih
      change (step (seq n)).length = n + 1 ∧
        (∀ q ∈ step (seq n), q.Prime ∧ q % 24 = 13) ∧
        (step (seq n)).Pairwise (fun a b => b ≡ 1 [MOD a])
      simp only [step, dif_pos hprime]
      set r := Classical.choose (exists_next_prime (seq n) hprime)
      obtain ⟨hrp, hrmod, hrcrt⟩ := Classical.choose_spec (exists_next_prime (seq n) hprime)
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hL | hr
        · exact hprime q hL
        · simp at hr; exact hr ▸ ⟨hrp, hrmod⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp at hb; exact hb ▸ hrcrt a ha
  have hpref : ∀ m n : ℕ, m ≤ n → (seq m).IsPrefix (seq n) := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; exact List.prefix_rfl
    | succ n ih =>
      by_cases heq : m = n + 1
      · subst heq; exact List.prefix_rfl
      · refine (ih (by omega)).trans ?_
        obtain ⟨_, hprime, _⟩ := hinv n
        change (seq n).IsPrefix (step (seq n))
        simp only [step, dif_pos hprime]
        exact List.prefix_append _ _
  let p : ℕ → ℕ := fun n => (seq (n + 1)).get ⟨n, by rw [(hinv (n + 1)).1]; omega⟩
  have hget : ∀ i m : ℕ, (him : i < m) →
      (seq m).get ⟨i, by rw [(hinv m).1]; exact him⟩ = p i := by
    intro i m him
    have hp_pref := hpref (i + 1) m (by omega)
    obtain ⟨t, ht⟩ := hp_pref
    change (seq m).get ⟨i, _⟩ = (seq (i + 1)).get ⟨i, _⟩
    simp only [List.get_eq_getElem]
    have : (seq m)[i]'(by rw [(hinv m).1]; exact him) =
        (seq (i + 1) ++ t)[i]'(by rw [ht, (hinv m).1]; exact him) := by
      congr 1; exact ht.symm
    rw [this, List.getElem_append_left (by rw [(hinv (i + 1)).1]; omega)]
  have hp_prime : ∀ n, (p n).Prime ∧ p n % 24 = 13 := by
    intro n
    exact (hinv (n + 1)).2.1 (p n) (List.get_mem _ _)
  have hp_mod : ∀ i j, i < j → p j ≡ 1 [MOD p i] := by
    intro i j hij
    have hpw := (hinv (j + 1)).2.2
    rw [List.pairwise_iff_get] at hpw
    have hres := hpw ⟨i, by rw [(hinv (j + 1)).1]; omega⟩
                     ⟨j, by rw [(hinv (j + 1)).1]; omega⟩
                     (by show i < j; exact hij)
    rw [hget i (j + 1) (by omega)] at hres
    exact hres
  refine ⟨p, hp_prime, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact noniso_of_mod_one (hp_prime i).1 (hp_prime i).2 (hp_prime j).1 (hp_mod i j hlt)
  · rintro ⟨φ⟩
    exact noniso_of_mod_one (hp_prime j).1 (hp_prime j).2 (hp_prime i).1 (hp_mod j i hgt) ⟨φ.symm⟩

end OMA.P_mo_442186_c2_R1_H1

theorem mo442186_sol_h1 : OMA.R_mo_442186_c2_R1.H1 := by
  refine ⟨?_, OMA.P_mo_442186_c2_R1_H1.exists_inf_noniso_seq⟩
  intro p hp hmod
  have hpos : 0 < p := hp.pos
  have hp4 : p % 4 = 1 := by omega
  refine ⟨Nat.cast_ne_zero.mpr hp.ne_zero, by norm_num,
    OMA.P_mo_442186_c2_R1_H1.mul_eq_zero_imp hp hmod,
    fun w => by ext q; simp,
    OMA.P_mo_442186_c2_R1_H1.splitEquiv p hpos,
    OMA.P_mo_442186_c2_R1_H1.maxOrder p hp4,
    fun q => by
      simp [OMA.P_mo_442186_c2_R1_H1.splitEquiv, OMA.P_mo_442186_c2_R1_H1.splitFwd,
        OMA.P_mo_442186_c2_R1_H1.splitAlgHomQ, OMA.P_mo_442186_c2_R1_H1.splitMat,
        Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply],
    fun _ => Iff.rfl,
    OMA.P_mo_442186_c2_R1_H1.isOrder_maxOrder p hp4,
    OMA.P_mo_442186_c2_R1_H1.isMaximal_maxOrder hp hmod hp4,
    OMA.P_mo_442186_c2_R1_H1.torsion_free_proj hp hmod hpos hp4⟩
end OMAWrapH1

section OMAWrapH21

-- Credit: @bigdegenenergy

open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1_H2_R1

namespace OMA.P_mo_442186_c2_R1_H2_R1_H1

def nextSide {E : ℕ} (hE : 1 ≤ E) : Equiv.Perm (Fin (2 * E)) where
  toFun k := ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + (2 * E - 1)) % (2 * E), Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + 1 + (2 * E - 1) = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + (2 * E - 1) + 1 = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

def antipode {E : ℕ} (hE : 1 ≤ E) : Equiv.Perm (Fin (2 * E)) where
  toFun k := ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + E + E = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + E + E = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

def cornerPerm {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) :
    Equiv.Perm (Fin (2 * E)) :=
  p.trans (nextSide hE)

noncomputable def cycleWord {α : Type*} (σ : Equiv.Perm α) (k : α) : FreeGroup α :=
  (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
    FreeGroup.of (σ^[i.1] k)).prod

def sidePairingRels {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) :
    Set (FreeGroup (Fin (2 * E))) :=
  { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (p k)) ∨
        (∃ k : Fin (2 * E), w = cycleWord (cornerPerm hE p) k) }

abbrev SidePairingGroup {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) :=
  PresentedGroup (sidePairingRels hE p)

def HasOneAntipodalFixed {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) : Prop :=
  ((∃! e : Fin E, p ⟨e.1, by omega⟩ = antipode hE ⟨e.1, by omega⟩) ∧
    (∀ k : Fin (2 * E), ∀ n : ℕ, (cornerPerm hE p)^[n] k ≠ antipode hE k)) ∨
  ((∀ k : Fin (2 * E), p k ≠ antipode hE k) ∧
    (∃ k₀ : Fin (2 * E),
      (∃ n : ℕ, (cornerPerm hE p)^[n] k₀ = antipode hE k₀) ∧
      ∀ k : Fin (2 * E), (∃ n : ℕ, (cornerPerm hE p)^[n] k = antipode hE k) →
        ∃ m : ℕ, (cornerPerm hE p)^[m] k₀ = k))

/-! ### Part 1: Orbit counting, permutation sign, and antipodal parity -/

section CycleCount

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
noncomputable def orbitFinset (τ : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => ∃ n : ℕ, τ^[n] x = y

lemma mem_orbitFinset {τ : Equiv.Perm α} {x y : α} :
    y ∈ orbitFinset τ x ↔ ∃ n : ℕ, τ^[n] x = y := by
  classical
  simp [orbitFinset]

lemma self_mem_orbitFinset (τ : Equiv.Perm α) (x : α) : x ∈ orbitFinset τ x :=
  mem_orbitFinset.mpr ⟨0, rfl⟩

lemma mem_periodicPts_perm (τ : Equiv.Perm α) (x : α) : x ∈ Function.periodicPts τ :=
  ⟨orderOf τ, orderOf_pos τ, by
    change (τ ^ orderOf τ) x = x
    rw [pow_orderOf_eq_one]; rfl⟩

lemma orbitFinset_symm {τ : Equiv.Perm α} {x y : α} (h : y ∈ orbitFinset τ x) :
    x ∈ orbitFinset τ y := by
  rw [mem_orbitFinset] at h ⊢
  obtain ⟨n, rfl⟩ := h
  have hper : Function.IsPeriodicPt τ (Function.minimalPeriod τ x) x :=
    Function.isPeriodicPt_minimalPeriod (⇑τ) x
  have hpos : 0 < Function.minimalPeriod τ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm τ x)
  set m := Function.minimalPeriod τ x
  use m - n % m
  rw [← Function.iterate_add_apply]
  have h1 : m - n % m + n = (n / m + 1) * m := by
    have hdm := Nat.div_add_mod n m
    have hlt : n % m < m := Nat.mod_lt n hpos
    have hmul : (n / m + 1) * m = m * (n / m) + m := by ring
    omega
  rw [h1, mul_comm, Function.iterate_mul]
  exact Function.IsFixedPt.iterate hper (n / m + 1)

lemma orbitFinset_eq_of_mem {τ : Equiv.Perm α} {x y : α} (h : y ∈ orbitFinset τ x) :
    orbitFinset τ x = orbitFinset τ y := by
  ext z
  simp only [mem_orbitFinset]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨k, hk⟩ := mem_orbitFinset.mp (orbitFinset_symm h)
    exact ⟨m + k, by rw [Function.iterate_add_apply, hk]⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨k, rfl⟩ := mem_orbitFinset.mp h
    exact ⟨m + k, by rw [Function.iterate_add_apply]⟩

lemma orbitFinset_eq_iff {τ : Equiv.Perm α} {x y : α} :
    orbitFinset τ x = orbitFinset τ y ↔ ∃ n : ℕ, τ^[n] x = y := by
  constructor
  · intro h
    have hy : y ∈ orbitFinset τ x := by rw [h]; exact self_mem_orbitFinset τ y
    exact mem_orbitFinset.mp hy
  · intro h
    exact orbitFinset_eq_of_mem (mem_orbitFinset.mpr h)

lemma orbitFinset_apply (τ : Equiv.Perm α) (x : α) :
    orbitFinset τ (τ x) = orbitFinset τ x :=
  (orbitFinset_eq_of_mem (mem_orbitFinset.mpr ⟨1, rfl⟩)).symm

noncomputable def numCycles (τ : Equiv.Perm α) : ℕ :=
  (Finset.univ.image (orbitFinset τ)).card

lemma orbitFinset_eq_singleton_iff {τ : Equiv.Perm α} {x : α} :
    orbitFinset τ x = {x} ↔ τ x = x := by
  constructor
  · intro h
    have hmem : τ x ∈ orbitFinset τ x := mem_orbitFinset.mpr ⟨1, rfl⟩
    rw [h, Finset.mem_singleton] at hmem
    exact hmem
  · intro h
    ext y
    simp only [mem_orbitFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      exact Function.IsFixedPt.iterate h n
    · rintro rfl; exact ⟨0, rfl⟩

lemma mem_orbitFinset_iff_sameCycle {τ : Equiv.Perm α} {x y : α} :
    y ∈ orbitFinset τ x ↔ τ.SameCycle x y := by
  rw [mem_orbitFinset]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp [Equiv.Perm.coe_pow]⟩
  · rintro ⟨n, rfl⟩
    have hpos : 0 < orderOf τ := orderOf_pos τ
    set m : ℕ := orderOf τ
    let k : ℕ := (n % (m : ℤ)).toNat
    have hk_eq : (k : ℤ) = n % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
    have hm : τ ^ (m : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    refine ⟨k, ?_⟩
    have hdiv : n = (n % (m : ℤ)) + (m : ℤ) * (n / (m : ℤ)) := by
      have := Int.emod_add_mul_ediv n (m : ℤ); omega
    rw [hdiv, zpow_add, Equiv.Perm.mul_apply, zpow_mul, hm, one_zpow, Equiv.Perm.one_apply,
      ← hk_eq, zpow_natCast, Equiv.Perm.coe_pow]

lemma orbitFinset_eq_cycle_support {τ c : Equiv.Perm α} (hc : c ∈ τ.cycleFactorsFinset)
    {x : α} (hx : x ∈ c.support) : orbitFinset τ x = c.support := by
  have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hiter : ∀ n : ℕ, τ^[n] x = c^[n] x ∧ c^[n] x ∈ c.support := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      refine ⟨(hsame _ ih.2).symm, ?_⟩
      exact Equiv.Perm.mem_support.mpr fun h0 =>
        (Equiv.Perm.mem_support.mp ih.2) (c.injective h0)
  ext y
  rw [mem_orbitFinset]
  constructor
  · rintro ⟨n, rfl⟩
    rw [(hiter n).1]; exact (hiter n).2
  · intro hy
    have hsc : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    obtain ⟨k, hk⟩ := mem_orbitFinset.mp (mem_orbitFinset_iff_sameCycle.mpr hsc)
    exact ⟨k, by rw [(hiter k).1, hk]⟩

lemma numCycles_eq_fixed_add_cycleFactors (τ : Equiv.Perm α) :
    numCycles τ = (Finset.univ.filter fun x => τ x = x).card + τ.cycleFactorsFinset.card := by
  classical
  have hdisj : Disjoint
      ((Finset.univ.filter fun x => τ x = x).image (fun x => ({x} : Finset α)))
      (τ.cycleFactorsFinset.image Equiv.Perm.support) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨c, hc, hcS⟩
    have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hcard : 2 ≤ c.support.card := hc_cyc.two_le_card_support
    rw [hcS] at hcard
    simp at hcard
  have hunion : Finset.univ.image (orbitFinset τ) =
      ((Finset.univ.filter fun x => τ x = x).image (fun x => ({x} : Finset α))) ∪
      (τ.cycleFactorsFinset.image Equiv.Perm.support) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : τ x = x
      · left; exact ⟨x, hx, (orbitFinset_eq_singleton_iff.mpr hx).symm⟩
      · right
        have hxsup : x ∈ τ.support := Equiv.Perm.mem_support.mpr hx
        obtain ⟨c, hc, hxc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hxsup
        exact ⟨c, hc, (orbitFinset_eq_cycle_support hc hxc).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨x, orbitFinset_eq_singleton_iff.mpr hx⟩
      · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        obtain ⟨x, hx⟩ := hcyc.nonempty_support
        exact ⟨x, orbitFinset_eq_cycle_support hc hx⟩
  rw [numCycles, hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · exact Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)
  · apply Finset.card_image_of_injOn
    intro c1 hc1 c2 hc2 hsup
    by_contra hne
    have hdis := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc1 hc2 hne).disjoint_support
    obtain ⟨x, hx1⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1).1.nonempty_support
    exact Finset.disjoint_left.mp hdis hx1 (hsup ▸ hx1)

lemma sign_eq_neg_one_pow_sub_numCycles (τ : Equiv.Perm α) :
    Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (Fintype.card α - numCycles τ) := by
  classical
  have hprod : τ.cycleFactorsFinset.noncommProd id
      (fun a ha b hb hab => (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ ha hb hab).commute) = τ :=
    Equiv.Perm.cycleFactorsFinset_noncommProd τ _
  have hsign : Equiv.Perm.sign τ = ∏ c ∈ τ.cycleFactorsFinset, Equiv.Perm.sign c := by
    have hgen : ∀ (s : Finset (Equiv.Perm α))
        (hcomm : Set.Pairwise (s : Set (Equiv.Perm α)) (fun a b => Commute (id a) (id b))),
        Equiv.Perm.sign (s.noncommProd id hcomm) = ∏ c ∈ s, Equiv.Perm.sign c := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; rw [Finset.noncommProd_empty, map_one, Finset.prod_empty]
      | insert a s ha ih =>
        intro hcomm
        have hcomm' : Set.Pairwise (s : Set (Equiv.Perm α)) (fun x y => Commute (id x) (id y)) :=
          hcomm.mono (Finset.subset_insert a s)
        rw [Finset.noncommProd_insert_of_notMem s a id hcomm ha, map_mul, ih hcomm',
          Finset.prod_insert ha, id_eq]
    conv_lhs => rw [← hprod]
    exact hgen _ _
  have hsign2 : ∏ c ∈ τ.cycleFactorsFinset, Equiv.Perm.sign c =
      ∏ c ∈ τ.cycleFactorsFinset, (-1 : ℤˣ) ^ (c.support.card - 1) := by
    apply Finset.prod_congr rfl
    intro c hc
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    rw [hcyc.sign]
    have hpos : 1 ≤ c.support.card := by have := hcyc.two_le_card_support; omega
    have : c.support.card = (c.support.card - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    simp
  rw [hsign, hsign2, Finset.prod_pow_eq_pow_sum]
  have hsum_sup : ∑ c ∈ τ.cycleFactorsFinset, c.support.card = τ.support.card := by
    have hbi : τ.support = τ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext x
      rw [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    rw [hbi, Finset.card_biUnion]
    intro c1 hc1 c2 hc2 hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc1 hc2 hne).disjoint_support
  have hsum_sub : ∑ c ∈ τ.cycleFactorsFinset, (c.support.card - 1) =
      τ.support.card - τ.cycleFactorsFinset.card := by
    have hle : ∀ c ∈ τ.cycleFactorsFinset, 1 ≤ c.support.card := fun c hc => by
      have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support; omega
    have hadd : (∑ c ∈ τ.cycleFactorsFinset, (c.support.card - 1)) + τ.cycleFactorsFinset.card =
        ∑ c ∈ τ.cycleFactorsFinset, c.support.card := by
      have hcard1 : τ.cycleFactorsFinset.card = ∑ _c ∈ τ.cycleFactorsFinset, 1 := by simp
      rw [hcard1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c hc; have := hle c hc; omega
    omega
  have hfix : (Finset.univ.filter fun x => τ x = x).card + τ.support.card = Fintype.card α := by
    have hcompl : (Finset.univ.filter fun x => τ x = x) = τ.supportᶜ := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hcompl, Finset.card_compl]
    have := Finset.card_le_univ τ.support
    omega
  rw [hsum_sub, numCycles_eq_fixed_add_cycleFactors]
  congr 1
  omega

end CycleCount

/-! ### Part 1B: 6-line antipodal parity theorem on `Fin E` -/

section AntipodalParity

def projE {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) : Fin E :=
  ⟨k.1 % E, Nat.mod_lt _ (by omega)⟩

def liftE {E : ℕ} (e : Fin E) : Fin (2 * E) :=
  ⟨e.1, by omega⟩

lemma projE_liftE {E : ℕ} (hE : 1 ≤ E) (e : Fin E) : projE hE (liftE e) = e := by
  ext; simp [projE, liftE, Nat.mod_eq_of_lt e.2]

lemma projE_antipode {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) :
    projE hE (antipode hE k) = projE hE k := by
  ext; dsimp [projE, antipode]
  have hk := k.2
  by_cases h : k.1 < E
  · have h1 : (k.1 + E) % (2 * E) = k.1 + E := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_right]
  · have h1 : (k.1 + E) % (2 * E) = k.1 - E := by
      have : k.1 + E = (k.1 - E) + 2 * E := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : k.1 = (k.1 - E) + E := by omega
    conv_rhs => rw [this]
    rw [Nat.add_mod_right]

lemma projE_eq_iff {E : ℕ} (hE : 1 ≤ E) {x y : Fin (2 * E)} :
    projE hE x = projE hE y ↔ x = y ∨ x = antipode hE y := by
  constructor
  · intro h
    have hval : x.1 % E = y.1 % E := congrArg Fin.val h
    have hx := x.2; have hy := y.2
    by_cases h1 : x.1 < E <;> by_cases h2 : y.1 < E
    · left; ext; rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    · right; ext; dsimp [antipode]
      have hy2 : y.1 % E = y.1 - E := by
        have : y.1 = (y.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, hy2] at hval
      have : (y.1 + E) % (2 * E) = y.1 - E := by
        have : y.1 + E = (y.1 - E) + 2 * E := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · right; ext; dsimp [antipode]
      have hx2 : x.1 % E = x.1 - E := by
        have : x.1 = (x.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hx2, Nat.mod_eq_of_lt h2] at hval
      have : (y.1 + E) % (2 * E) = y.1 + E := Nat.mod_eq_of_lt (by omega)
      omega
    · left; ext
      have hx2 : x.1 % E = x.1 - E := by
        have : x.1 = (x.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hy2 : y.1 % E = y.1 - E := by
        have : y.1 = (y.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact projE_antipode hE y

lemma antipode_ne_self {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) : antipode hE k ≠ k := by
  intro h
  have hv : (k.1 + E) % (2 * E) = k.1 := congrArg Fin.val h
  have hk := k.2
  by_cases hlt : k.1 < E
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have : (k.1 + E) % (2 * E) = k.1 - E := by
      have : k.1 + E = (k.1 - E) + 2 * E := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

def nextBar {E : ℕ} (hE : 1 ≤ E) : Equiv.Perm (Fin E) where
  toFun k := ⟨(k.1 + 1) % E, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + (E - 1)) % E, Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + 1 + (E - 1) = k.1 + E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + (E - 1) + 1 = k.1 + E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma projE_nextSide {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) :
    projE hE (nextSide hE k) = nextBar hE (projE hE k) := by
  ext; dsimp [projE, nextSide, nextBar]
  have hdvd : E ∣ 2 * E := ⟨2, by ring⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.add_mod (k.1 % E)]
  simp [Nat.mod_mod]

lemma nextBar_numCycles {E : ℕ} (hE : 1 ≤ E) : numCycles (nextBar hE) = 1 := by
  have hiter : ∀ (n : ℕ) (k : Fin E), ((nextBar hE)^[n] k).1 = (k.1 + n) % E := by
    intro n
    induction n with
    | zero => intro k; simp [Nat.mod_eq_of_lt k.2]
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply']
      change (((nextBar hE)^[n] k).1 + 1) % E = (k.1 + (n + 1)) % E
      rw [ih k, Nat.mod_add_mod, add_assoc]
  have htrans : ∀ x y : Fin E, orbitFinset (nextBar hE) x = orbitFinset (nextBar hE) y := by
    intro x y
    rw [orbitFinset_eq_iff]
    refine ⟨(y.1 + E - x.1) % E, ?_⟩
    ext
    rw [hiter]
    have hx := x.2; have hy := y.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : x.1 + (y.1 + E - x.1) = y.1 + E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have himg : Finset.univ.image (orbitFinset (nextBar hE)) =
      {orbitFinset (nextBar hE) ⟨0, by omega⟩} := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact htrans x ⟨0, by omega⟩
    · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
  rw [numCycles, himg, Finset.card_singleton]

def pBar {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) : Equiv.Perm (Fin E) where
  toFun e := projE hE (p (liftE e))
  invFun e := projE hE (p (liftE e))
  left_inv e := by
    dsimp only
    have h1 : liftE (projE hE (p (liftE e))) = p (liftE e) ∨
        liftE (projE hE (p (liftE e))) = antipode hE (p (liftE e)) :=
      (projE_eq_iff hE).mp (projE_liftE hE _)
    rcases h1 with h1 | h1
    · rw [h1, hp_inv, projE_liftE]
    · rw [h1, hp_anti, hp_inv, projE_antipode, projE_liftE]
  right_inv e := by
    dsimp only
    have h1 : liftE (projE hE (p (liftE e))) = p (liftE e) ∨
        liftE (projE hE (p (liftE e))) = antipode hE (p (liftE e)) :=
      (projE_eq_iff hE).mp (projE_liftE hE _)
    rcases h1 with h1 | h1
    · rw [h1, hp_inv, projE_liftE]
    · rw [h1, hp_anti, hp_inv, projE_antipode, projE_liftE]

lemma projE_p {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (k : Fin (2 * E)) :
    projE hE (p k) = pBar hE p hp_inv hp_anti (projE hE k) := by
  dsimp [pBar]
  have h1 : liftE (projE hE k) = k ∨ liftE (projE hE k) = antipode hE k :=
    (projE_eq_iff hE).mp (projE_liftE hE _)
  rcases h1 with h1 | h1
  · rw [h1]
  · rw [h1, hp_anti, projE_antipode]

lemma pBar_involution {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (e : Fin E) :
    pBar hE p hp_inv hp_anti (pBar hE p hp_inv hp_anti e) = e :=
  (pBar hE p hp_inv hp_anti).left_inv e

lemma pBar_fix_iff {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k) (hp_fix : ∀ k, p k ≠ k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (e : Fin E) :
    pBar hE p hp_inv hp_anti e = e ↔ p (liftE e) = antipode hE (liftE e) := by
  change projE hE (p (liftE e)) = e ↔ _
  conv_lhs => rhs; rw [← projE_liftE hE e]
  rw [projE_eq_iff hE]
  have hne := hp_fix (liftE e)
  tauto

lemma involution_numCycles {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (hinv : ∀ x, τ (τ x) = x) :
    2 * numCycles τ = Fintype.card α + (Finset.univ.filter fun x => τ x = x).card := by
  classical
  have hsup : 2 * τ.cycleFactorsFinset.card = τ.support.card := by
    have hbi : τ.support = τ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext x
      rw [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    rw [hbi, Finset.card_biUnion]
    · have h2 : ∀ c ∈ τ.cycleFactorsFinset, c.support.card = 2 := by
        intro c hc
        have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
        obtain ⟨x, hx⟩ := hcyc.nonempty_support
        have hcx_ne : c x ≠ x := Equiv.Perm.mem_support.mp hx
        have hcx_mem : c x ∈ c.support := Equiv.Perm.mem_support.mpr fun h0 => hcx_ne (c.injective h0)
        have hccx : c (c x) = x := by
          rw [hsame _ hcx_mem, hsame _ hx, hinv]
        have hsub : c.support = {x, c x} := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hy
            obtain ⟨z, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
            have hinv_c : c * c = 1 := by
              ext w
              by_cases hw : w ∈ c.support
              · have hcw : c w ∈ c.support := Equiv.Perm.mem_support.mpr fun h0 =>
                  (Equiv.Perm.mem_support.mp hw) (c.injective h0)
                change c (c w) = w
                rw [hsame _ hcw, hsame _ hw, hinv]
              · have hcw : c w = w := Equiv.Perm.notMem_support.mp hw
                simp [Equiv.Perm.mul_apply, hcw]
            have hpow : ∀ n : ℤ, c ^ n = 1 ∨ c ^ n = c := by
              intro n
              have hdiv : n = n % 2 + 2 * (n / 2) := (Int.emod_add_mul_ediv n 2).symm
              rw [hdiv, zpow_add, zpow_mul]
              have hc2 : c ^ (2 : ℤ) = 1 := by simpa [sq] using hinv_c
              rw [hc2, one_zpow, mul_one]
              have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
              rcases hmod with h0 | h1
              · left; simp [h0]
              · right; simp [h1]
            rcases hpow z with h0 | h1
            · left; simp [h0]
            · right; simp [h1]
          · rintro (rfl | rfl)
            · exact hx
            · exact hcx_mem
        rw [hsub, Finset.card_pair hcx_ne.symm]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro c1 hc1 c2 hc2 hne
      exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc1 hc2 hne).disjoint_support
  have hfix : (Finset.univ.filter fun x => τ x = x).card + τ.support.card = Fintype.card α := by
    have hcompl : (Finset.univ.filter fun x => τ x = x) = τ.supportᶜ := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hcompl, Finset.card_compl]
    have := Finset.card_le_univ τ.support; omega
  rw [numCycles_eq_fixed_add_cycleFactors]
  omega

lemma projE_cornerPerm {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (k : Fin (2 * E)) :
    projE hE (cornerPerm hE p k) =
      ((pBar hE p hp_inv hp_anti).trans (nextBar hE)) (projE hE k) := by
  dsimp [cornerPerm]
  rw [projE_nextSide, projE_p]

lemma projE_cornerPerm_iter {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (n : ℕ) (k : Fin (2 * E)) :
    projE hE ((cornerPerm hE p)^[n] k) =
      ((pBar hE p hp_inv hp_anti).trans (nextBar hE))^[n] (projE hE k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, projE_cornerPerm]

lemma cornerPerm_antipode {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (k : Fin (2 * E)) :
    cornerPerm hE p (antipode hE k) = antipode hE (cornerPerm hE p k) := by
  dsimp [cornerPerm]
  rw [hp_anti]
  ext; dsimp [nextSide, antipode]
  have h1 : ((p k).1 + E) % (2 * E) + 1 ≡ (p k).1 + E + 1 [MOD 2 * E] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
  have h2 : ((p k).1 + 1) % (2 * E) + E ≡ (p k).1 + 1 + E [MOD 2 * E] :=
    Nat.ModEq.add_right E (Nat.mod_modEq _ _)
  have h3 : (p k).1 + E + 1 = (p k).1 + 1 + E := by omega
  change (((p k).1 + E) % (2 * E) + 1) % (2 * E) = (((p k).1 + 1) % (2 * E) + E) % (2 * E)
  exact h1.trans (by rw [h3]; exact h2.symm)

lemma cornerPerm_iter_antipode {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (n : ℕ) (k : Fin (2 * E)) :
    (cornerPerm hE p)^[n] (antipode hE k) = antipode hE ((cornerPerm hE p)^[n] k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      cornerPerm_antipode hE p hp_anti, ih]

lemma numCycles_sigmaBar {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) :
    let σ := cornerPerm hE p
    let σBar := (pBar hE p hp_inv hp_anti).trans (nextBar hE)
    let fixedOrbs := (Finset.univ.image (orbitFinset σ)).filter
      fun S => S.image (antipode hE) = S
    2 * numCycles σBar = numCycles σ + fixedOrbs.card := by
  classical
  intro σ σBar fixedOrbs
  -- Map each orbit S of σ to S.image (projE hE), which is an orbit of σBar!
  have hmap_orb : ∀ k : Fin (2 * E),
      (orbitFinset σ k).image (projE hE) = orbitFinset σBar (projE hE k) := by
    intro k
    ext e
    simp only [Finset.mem_image, mem_orbitFinset]
    constructor
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (projE_cornerPerm_iter hE p hp_inv hp_anti n k).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨σ^[n] k, ⟨n, rfl⟩, projE_cornerPerm_iter hE p hp_inv hp_anti n k⟩
  let f : Finset (Fin (2 * E)) → Finset (Fin E) := fun S => S.image (projE hE)
  let O := Finset.univ.image (orbitFinset σ)
  let OBar := Finset.univ.image (orbitFinset σBar)
  have hf_img : O.image f = OBar := by
    ext T
    simp only [Finset.mem_image, O, OBar, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨projE hE k, (hmap_orb k).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨orbitFinset σ (liftE e), ⟨liftE e, rfl⟩, by dsimp [f]; rw [hmap_orb, projE_liftE]⟩
  -- For each S ∈ O, fiber of f(S) in O is {S, S.image (antipode hE)}!
  have hanti_orb : ∀ k, (orbitFinset σ k).image (antipode hE) = orbitFinset σ (antipode hE k) := by
    intro k; ext y; simp only [Finset.mem_image, mem_orbitFinset]
    constructor
    · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, cornerPerm_iter_antipode hE p hp_anti n k⟩
    · rintro ⟨n, rfl⟩
      exact ⟨σ^[n] k, ⟨n, rfl⟩, (cornerPerm_iter_antipode hE p hp_anti n k).symm⟩
  have hfiber : ∀ S ∈ O,
      O.filter (fun S' => f S' = f S) = {S, S.image (antipode hE)} := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
    ext S'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS', hfeq⟩
      rcases Finset.mem_image.mp hS' with ⟨k', _, rfl⟩
      have h1 : orbitFinset σBar (projE hE k') = orbitFinset σBar (projE hE k) := by
        simpa [f, hmap_orb] using hfeq
      obtain ⟨n, hn⟩ := orbitFinset_eq_iff.mp h1.symm
      rw [← projE_cornerPerm_iter hE p hp_inv hp_anti n k] at hn
      rcases (projE_eq_iff hE).mp hn with hEq | hEq
      · left; exact (orbitFinset_eq_iff.mpr ⟨n, hEq⟩).symm
      · right
        rw [hanti_orb]
        have hEq2 : σ^[n] (antipode hE k) = k' := by
          rw [cornerPerm_iter_antipode hE p hp_anti, hEq]
          exact (antipode hE).left_inv k'
        exact (orbitFinset_eq_iff.mpr ⟨n, hEq2⟩).symm
    · rintro (rfl | rfl)
      · exact ⟨hS, rfl⟩
      · refine ⟨Finset.mem_image.mpr ⟨antipode hE k, Finset.mem_univ _, (hanti_orb k).symm⟩, ?_⟩
        rw [hanti_orb]
        dsimp [f]
        rw [hmap_orb, hmap_orb, projE_antipode]
  -- Count fibers via sum of fiber sizes: ∑_{T ∈ OBar} |fiber T| = |O|
  -- Wait: for T = f S, |fiber T| = 1 if S ∈ fixedOrbs, else 2!
  -- Actually even simpler: split O into fixedOrbs and O \ fixedOrbs!
  -- On fixedOrbs, f is injective; on O \ fixedOrbs, f is 2-to-1; images are disjoint!
  let nonFixed := O \ fixedOrbs
  have hdisj : Disjoint (fixedOrbs.image f) (nonFixed.image f) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT1 with ⟨S1, hS1, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨S2, hS2, hfeq⟩
    have hS1O : S1 ∈ O := (Finset.mem_filter.mp hS1).1
    have hS1fix : S1.image (antipode hE) = S1 := (Finset.mem_filter.mp hS1).2
    have hS2O : S2 ∈ O := (Finset.mem_sdiff.mp hS2).1
    have hS2not : S2 ∉ fixedOrbs := (Finset.mem_sdiff.mp hS2).2
    have hmem : S2 ∈ O.filter (fun S' => f S' = f S1) := Finset.mem_filter.mpr ⟨hS2O, hfeq⟩
    rw [hfiber S1 hS1O, hS1fix] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
    exact hS2not (hmem ▸ hS1)
  have hunion : OBar = fixedOrbs.image f ∪ nonFixed.image f := by
    rw [← Finset.image_union, ← hf_img]
    congr 1
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ O)).symm
  have hcard_fix : (fixedOrbs.image f).card = fixedOrbs.card := by
    apply Finset.card_image_of_injOn
    intro S1 hS1 S2 hS2 hfeq
    have hS1O : S1 ∈ O := (Finset.mem_filter.mp hS1).1
    have hS1fix : S1.image (antipode hE) = S1 := (Finset.mem_filter.mp hS1).2
    have hS2O : S2 ∈ O := (Finset.mem_filter.mp hS2).1
    have hmem : S2 ∈ O.filter (fun S' => f S' = f S1) := Finset.mem_filter.mpr ⟨hS2O, hfeq.symm⟩
    rw [hfiber S1 hS1O, hS1fix] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
    exact hmem.symm
  have hcard_nonfix : 2 * (nonFixed.image f).card = nonFixed.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := nonFixed) (t := nonFixed.image f)
      (fun x hx => Finset.mem_image_of_mem f hx)
    rw [hsum]
    have h2 : ∀ T ∈ nonFixed.image f, (nonFixed.filter fun S => f S = T).card = 2 := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      have hSO : S ∈ O := (Finset.mem_sdiff.mp hS).1
      have hSnot : S.image (antipode hE) ≠ S := fun heq =>
        (Finset.mem_sdiff.mp hS).2 (Finset.mem_filter.mpr ⟨hSO, heq⟩)
      have hsub : nonFixed.filter (fun S' => f S' = f S) = {S, S.image (antipode hE)} := by
        ext S'
        constructor
        · intro h
          have h1 : S' ∈ O.filter (fun S' => f S' = f S) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1,
              (Finset.mem_filter.mp h).2⟩
          rwa [hfiber S hSO] at h1
        · intro h
          have h1 : S' ∈ O.filter (fun S' => f S' = f S) := by rwa [hfiber S hSO]
          have hS'O := (Finset.mem_filter.mp h1).1
          have hf' := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hS'O, ?_⟩, hf'⟩
          intro hfix
          rcases Finset.mem_insert.mp h with rfl | hEq
          · exact hSnot (Finset.mem_filter.mp hfix).2
          · rw [Finset.mem_singleton] at hEq
            subst hEq
            have hanti2 : (S.image (antipode hE)).image (antipode hE) = S := by
              rw [Finset.image_image]
              have hcomp : (antipode hE) ∘ (antipode hE) = id := by
                funext x; exact (antipode hE).left_inv x
              rw [hcomp, Finset.image_id]
            exact hSnot ((Finset.mem_filter.mp hfix).2.symm.trans hanti2)
      rw [hsub, Finset.card_pair hSnot.symm]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hO_split : fixedOrbs.card + nonFixed.card = O.card := by
    have h1 : nonFixed.card + fixedOrbs.card = O.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ O)
    omega
  change 2 * OBar.card = O.card + fixedOrbs.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add, hcard_fix, hcard_nonfix]
  omega

/-- The 6-line antipodal parity theorem: if `f_E + f_V = 1`, then `4 ∣ (E + 1 - V)` (in `ℤ`). -/
theorem antipodal_parity_dvd_four {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k) (hp_fix : ∀ k, p k ≠ k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k))
    (hone : HasOneAntipodalFixed hE p) :
    (4 : ℤ) ∣ ((E : ℤ) + 1 - (numCycles (cornerPerm hE p) : ℤ)) := by
  classical
  let σ := cornerPerm hE p
  let pb := pBar hE p hp_inv hp_anti
  let nb := nextBar hE
  let σb := pb.trans nb
  have hsign_eq : Equiv.Perm.sign σb = Equiv.Perm.sign pb * Equiv.Perm.sign nb := by
    change Equiv.Perm.sign (nb * pb) = Equiv.Perm.sign pb * Equiv.Perm.sign nb
    rw [map_mul, mul_comm]
  rw [sign_eq_neg_one_pow_sub_numCycles σb,
      sign_eq_neg_one_pow_sub_numCycles pb,
      sign_eq_neg_one_pow_sub_numCycles nb,
      Fintype.card_fin, nextBar_numCycles hE, ← pow_add] at hsign_eq
  -- (-1)^a = (-1)^b ↔ (2 : ℤ) ∣ (a - b)
  have hpar : (E - numCycles σb) % 2 = ((E - numCycles pb) + (E - 1)) % 2 := by
    have hcast : ((-1 : ℤ) ^ (E - numCycles σb)) = (-1 : ℤ) ^ ((E - numCycles pb) + (E - 1)) := by
      have := congrArg (Units.val : ℤˣ → ℤ) hsign_eq
      simpa using this
    by_cases h1 : Even (E - numCycles σb) <;> by_cases h2 : Even ((E - numCycles pb) + (E - 1))
    · rw [Nat.even_iff.mp h1, Nat.even_iff.mp h2]
    · rw [h1.neg_one_pow, (Nat.not_even_iff_odd.mp h2).neg_one_pow] at hcast; omega
    · rw [(Nat.not_even_iff_odd.mp h1).neg_one_pow, h2.neg_one_pow] at hcast; omega
    · rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h1),
          Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h2)]
  have hpb := involution_numCycles pb (pBar_involution hE p hp_inv hp_anti)
  rw [Fintype.card_fin] at hpb
  have hσb := numCycles_sigmaBar hE p hp_inv hp_anti
  have hle_σb : numCycles σb ≤ E := by
    have : numCycles σb ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_image_le
    simpa using this
  have hle_pb : numCycles pb ≤ E := by
    have : numCycles pb ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_image_le
    simpa using this
  -- Compute fixed-point counts f_E and f_V from hone
  let fE_set := Finset.univ.filter fun e : Fin E => pb e = e
  let fV_set := (Finset.univ.image (orbitFinset σ)).filter fun S => S.image (antipode hE) = S
  have hsum_f : fE_set.card + fV_set.card = 1 := by
    rcases hone with ⟨⟨e0, he0, he0_uniq⟩, hnoV⟩ | ⟨hnoE, ⟨k0, hk0_anti, hk0_uniq⟩⟩
    · have hfE : fE_set.card = 1 := by
        have : fE_set = {e0} := by
          ext e
          simp only [fE_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [pBar_fix_iff hE p hp_inv hp_fix hp_anti]
          exact ⟨fun h => he0_uniq e h, fun h => h ▸ he0⟩
        rw [this, Finset.card_singleton]
      have hfV : fV_set.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hfix
        rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
        have hmem : antipode hE k ∈ orbitFinset σ k := by
          rw [← hfix]
          exact Finset.mem_image_of_mem (antipode hE) (self_mem_orbitFinset σ k)
        rcases mem_orbitFinset.mp hmem with ⟨n, hn⟩
        exact hnoV k n hn
      omega
    · have hfE : fE_set.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ hfix
        rw [pBar_fix_iff hE p hp_inv hp_fix hp_anti] at hfix
        exact hnoE (liftE e) hfix
      have hfV : fV_set.card = 1 := by
        have : fV_set = {orbitFinset σ k0} := by
          ext S
          simp only [fV_set, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨k, rfl⟩, hfix⟩
            have hmem : antipode hE k ∈ orbitFinset σ k := by
              rw [← hfix]; exact Finset.mem_image_of_mem _ (self_mem_orbitFinset σ k)
            obtain ⟨m, hm⟩ := hk0_uniq k (mem_orbitFinset.mp hmem)
            exact (orbitFinset_eq_iff.mpr ⟨m, hm⟩).symm
          · rintro rfl
            refine ⟨⟨k0, rfl⟩, ?_⟩
            have hanti_orb : (orbitFinset σ k0).image (antipode hE) =
                orbitFinset σ (antipode hE k0) := by
              ext y; simp only [Finset.mem_image, mem_orbitFinset]
              constructor
              · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
                exact ⟨n, cornerPerm_iter_antipode hE p hp_anti n k0⟩
              · rintro ⟨n, rfl⟩
                exact ⟨σ^[n] k0, ⟨n, rfl⟩, (cornerPerm_iter_antipode hE p hp_anti n k0).symm⟩
            rw [hanti_orb]
            exact (orbitFinset_eq_iff.mpr hk0_anti).symm
        rw [this, Finset.card_singleton]
      omega
  change 2 * numCycles pb = E + fE_set.card at hpb
  change 2 * numCycles σb = numCycles σ + fV_set.card at hσb
  change (4 : ℤ) ∣ ((E : ℤ) + 1 - (numCycles σ : ℤ))
  have hdiff_even : (2 : ℤ) ∣ (((E : ℤ) - numCycles σb) - (((E : ℤ) - numCycles pb) + ((E : ℤ) - 1))) := by
    omega
  obtain ⟨t, ht⟩ := hdiff_even
  have hcases : (fE_set.card = 1 ∧ fV_set.card = 0) ∨ (fE_set.card = 0 ∧ fV_set.card = 1) := by
    omega
  rcases hcases with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
  · refine ⟨1 - (numCycles σb : ℤ) - t, by omega⟩
  · refine ⟨t + (numCycles pb : ℤ), by omega⟩

end AntipodalParity

/-! ### Part 2: Ribbon Presentations and Move 1 (Cycle Merging) -/

section RibbonMerge

def IsSingleCycle {α : Type*} (c : Equiv.Perm α) : Prop :=
  ∀ x y : α, ∃ n : ℕ, c^[n] x = y

def ribbonRels {α : Type*} (p σ : Equiv.Perm α) : Set (FreeGroup α) :=
  { w | (∃ k : α, w = FreeGroup.of k * FreeGroup.of (p k)) ∨
        (∃ k : α, w = cycleWord σ k) }

abbrev RibbonGroup {α : Type*} (p σ : Equiv.Perm α) :=
  PresentedGroup (ribbonRels p σ)

lemma nextSide_isSingleCycle {E : ℕ} (hE : 1 ≤ E) : IsSingleCycle (nextSide hE) := by
  have hiter : ∀ (n : ℕ) (k : Fin (2 * E)), ((nextSide hE)^[n] k).1 = (k.1 + n) % (2 * E) := by
    intro n
    induction n with
    | zero => intro k; simp [Nat.mod_eq_of_lt k.2]
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply']
      change (((nextSide hE)^[n] k).1 + 1) % (2 * E) = (k.1 + (n + 1)) % (2 * E)
      rw [ih k, Nat.mod_add_mod, add_assoc]
  intro x y
  refine ⟨(y.1 + 2 * E - x.1) % (2 * E), ?_⟩
  ext
  rw [hiter]
  have hx := x.2; have hy := y.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : x.1 + (y.1 + 2 * E - x.1) = y.1 + 2 * E := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

lemma minimalPeriod_eq_card_orbitFinset {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod σ x = (orbitFinset σ x).card := by
  classical
  have hper : Function.IsPeriodicPt σ (Function.minimalPeriod σ x) x :=
    Function.isPeriodicPt_minimalPeriod (⇑σ) x
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)
  set m := Function.minimalPeriod σ x
  have himg : orbitFinset σ x = Finset.univ.image (fun i : Fin m => σ^[i.1] x) := by
    ext y
    rw [mem_orbitFinset, Finset.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨⟨n % m, Nat.mod_lt n hpos⟩, Finset.mem_univ _, ?_⟩
      have hdiv : n = n % m + (n / m) * m := by
        have := Nat.div_add_mod n m; ring_nf at this ⊢; omega
      conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
      rw [Function.IsFixedPt.iterate hper (n / m)]
    · rintro ⟨i, _, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij

lemma minimalPeriod_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
  rw [minimalPeriod_eq_card_orbitFinset, minimalPeriod_eq_card_orbitFinset, orbitFinset_apply]

lemma minimalPeriod_iterate {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) (n : ℕ) :
    Function.minimalPeriod σ (σ^[n] x) = Function.minimalPeriod σ x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', minimalPeriod_apply, ih]

lemma list_prod_rotate_eq_one_iff {G : Type*} [Group G] (L₁ L₂ : List G) :
    (L₁ ++ L₂).prod = 1 ↔ (L₂ ++ L₁).prod = 1 := by
  rw [List.prod_append, List.prod_append]
  constructor <;> intro h
  · have h2 : L₂.prod = L₁.prod⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [h2, inv_mul_cancel]
  · have h1 : L₁.prod = L₂.prod⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [h1, inv_mul_cancel]

lemma cycleWord_map_succ_eq_one {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
    (f : α → G) (σ : Equiv.Perm α) (x : α)
    (h : FreeGroup.lift f (cycleWord σ x) = 1) :
    FreeGroup.lift f (cycleWord σ (σ x)) = 1 := by
  have hper : σ^[Function.minimalPeriod σ x] x = x :=
    Function.isPeriodicPt_minimalPeriod (⇑σ) x
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)
  have hm_eq : Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := minimalPeriod_apply σ x
  have hlift : ∀ y m (hm : Function.minimalPeriod σ y = m),
      FreeGroup.lift f (cycleWord σ y) = (List.ofFn fun i : Fin m => f (σ^[i.1] y)).prod := by
    intro y m hm
    unfold cycleWord
    rw [map_list_prod, List.map_ofFn]
    subst hm
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => by simp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Function.minimalPeriod σ x ≠ 0)
  rw [hlift x (k + 1) hk] at h
  rw [hlift (σ x) (k + 1) (hm_eq.trans hk)]
  have h1 : (List.ofFn fun i : Fin (k + 1) => f (σ^[i.1] x)) =
      [f x] ++ (List.ofFn fun i : Fin k => f (σ^[i.1 + 1] x)) := by
    rw [List.ofFn_succ]
    simp [Function.iterate_succ_apply']
  have h2 : (List.ofFn fun i : Fin (k + 1) => f (σ^[i.1] (σ x))) =
      (List.ofFn fun i : Fin k => f (σ^[i.1 + 1] x)) ++ [f x] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; exact hik)]
        simp only [List.getElem_ofFn]
        rw [← Function.iterate_succ_apply (⇑σ) i x]
      · have hieq : i = k := by simp at h1; omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        rw [← Function.iterate_succ_apply (⇑σ) i x, ← hk, hper]
  rw [h1] at h
  rw [h2]
  exact (list_prod_rotate_eq_one_iff _ _).mp h

lemma cycleWord_map_iterate_eq_one {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
    (f : α → G) (σ : Equiv.Perm α) (x : α) (n : ℕ)
    (h : FreeGroup.lift f (cycleWord σ x) = 1) :
    FreeGroup.lift f (cycleWord σ (σ^[n] x)) = 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact cycleWord_map_succ_eq_one f σ _ ih

lemma exists_cross_edge_of_two_le_numCycles {α : Type*} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hsingle : IsSingleCycle (p.trans σ)) (hV : 2 ≤ numCycles σ) :
    ∃ x : α, p x ∉ orbitFinset σ x := by
  by_contra hall
  push_neg at hall
  -- Every x has p x in its σ-orbit, so σ (p x) is in its σ-orbit, so p.trans σ preserves σ-orbits!
  have hstep : ∀ x : α, (p.trans σ) x ∈ orbitFinset σ x := by
    intro x
    have hx := hall x
    obtain ⟨n, hn⟩ := mem_orbitFinset.mp hx
    exact mem_orbitFinset.mpr ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; rfl⟩
  have hiter : ∀ (n : ℕ) (x : α), (p.trans σ)^[n] x ∈ orbitFinset σ x := by
    intro n
    induction n with
    | zero => intro x; exact self_mem_orbitFinset σ x
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply]
      have h1 := ih ((p.trans σ) x)
      rw [← orbitFinset_eq_of_mem (hstep x)] at h1
      exact h1
  -- Since numCycles σ ≥ 2, there exist x, y with different σ-orbits
  have hcard : 1 < (Finset.univ.image (orbitFinset σ)).card := by unfold numCycles at hV; omega
  obtain ⟨S1, hS1, S2, hS2, hne⟩ := Finset.one_lt_card.mp hcard
  rcases Finset.mem_image.mp hS1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hS2 with ⟨y, _, rfl⟩
  obtain ⟨n, hn⟩ := hsingle x y
  have hy : y ∈ orbitFinset σ x := hn ▸ hiter n x
  exact hne (orbitFinset_eq_of_mem hy)

/-- First-return map of a single cycle `c` on `α` (with `4 ≤ |α|`) to `α \ {x, y}` (`x ≠ y`). -/
def firstReturn2 {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (x y : α) (hxy : x ≠ y) (hcard : 4 ≤ Fintype.card α) :
    Equiv.Perm { z : α // z ≠ x ∧ z ≠ y } := by
  -- Helper: if c z ∉ S and c (c z) ∉ S, then c (c (c z)) ∈ S!
  have h3 : ∀ z : α, z ≠ x → z ≠ y →
      (c z ≠ x ∧ c z ≠ y) ∨ (c (c z) ≠ x ∧ c (c z) ≠ y) ∨ (c (c (c z)) ≠ x ∧ c (c (c z)) ≠ y) := by
    intro z hzx hzy
    by_contra h
    push_neg at h
    rcases h with ⟨h1, h2, h3⟩
    -- c z ∈ {x, y}, c^2 z ∈ {x, y}, c^3 z ∈ {x, y}: by pigeonhole two of c z, c^2 z, c^3 z are equal!
    have hcz : c z = x ∨ c z = y := if hx : c z = x then Or.inl hx else Or.inr (h1 hx)
    have hccz : c (c z) = x ∨ c (c z) = y := if hx : c (c z) = x then Or.inl hx else Or.inr (h2 hx)
    have hcccz : c (c (c z)) = x ∨ c (c (c z)) = y :=
      if hx : c (c (c z)) = x then Or.inl hx else Or.inr (h3 hx)
    have hper2 : c (c (c z)) = c z ∨ c (c z) = c z ∨ c (c (c z)) = c (c z) := by
      rcases hcz with hA | hA <;> rcases hccz with hB | hB <;> rcases hcccz with hC | hC <;>
        first
        | exact Or.inl (hC.trans hA.symm)
        | exact Or.inr (Or.inl (hB.trans hA.symm))
        | exact Or.inr (Or.inr (hC.trans hB.symm))
    have hsmall : ∀ w : α, w ∈ ({z, c z, c (c z)} : Finset α) := by
      intro w
      obtain ⟨n, rfl⟩ := hsingle z w
      have hmem_n : ∀ m : ℕ, c^[m] z ∈ ({z, c z, c (c z)} : Finset α) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
          rcases ih with h | h | h
          · right; left; rw [h]
          · right; right; rw [h]
          · rw [h]
            rcases hper2 with hA | hA | hA
            · right; left; exact hA
            · right; left; exact (congrArg c hA).trans hA
            · right; right; exact hA
      exact hmem_n n
    have hle : Fintype.card α ≤ 3 := by
      calc Fintype.card α = (Finset.univ : Finset α).card := rfl
        _ ≤ ({z, c z, c (c z)} : Finset α).card :=
            Finset.card_le_card (fun w _ => hsmall w)
        _ ≤ 3 := by
            calc ({z, c z, c (c z)} : Finset α).card
                ≤ ({c z, c (c z)} : Finset α).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c (c z)} : Finset α).card + 1 + 1 := by linarith [Finset.card_insert_le (c z) {c (c z)}]
              _ = 3 := by simp
    omega
  have hsingle_symm : IsSingleCycle c.symm := by
    intro a b
    obtain ⟨n, hn⟩ := hsingle b a
    refine ⟨n, ?_⟩
    have hiter_symm : ∀ m u, c.symm^[m] (c^[m] u) = u := by
      intro m
      induction m with
      | zero => intro u; rfl
      | succ m ih =>
        intro u
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', c.symm_apply_apply, ih]
    rw [← hn, hiter_symm]
  have h3_inv : ∀ z : α, z ≠ x → z ≠ y →
      (c.symm z ≠ x ∧ c.symm z ≠ y) ∨
      (c.symm (c.symm z) ≠ x ∧ c.symm (c.symm z) ≠ y) ∨
      (c.symm (c.symm (c.symm z)) ≠ x ∧ c.symm (c.symm (c.symm z)) ≠ y) := by
    intro z hzx hzy
    by_contra h
    push_neg at h
    rcases h with ⟨h1, h2, h3⟩
    have hcz : c.symm z = x ∨ c.symm z = y :=
      if hx : c.symm z = x then Or.inl hx else Or.inr (h1 hx)
    have hccz : c.symm (c.symm z) = x ∨ c.symm (c.symm z) = y :=
      if hx : c.symm (c.symm z) = x then Or.inl hx else Or.inr (h2 hx)
    have hcccz : c.symm (c.symm (c.symm z)) = x ∨ c.symm (c.symm (c.symm z)) = y :=
      if hx : c.symm (c.symm (c.symm z)) = x then Or.inl hx else Or.inr (h3 hx)
    have hper2 : c.symm (c.symm (c.symm z)) = c.symm z ∨
        c.symm (c.symm z) = c.symm z ∨ c.symm (c.symm (c.symm z)) = c.symm (c.symm z) := by
      rcases hcz with hA | hA <;> rcases hccz with hB | hB <;> rcases hcccz with hC | hC <;>
        first
        | exact Or.inl (hC.trans hA.symm)
        | exact Or.inr (Or.inl (hB.trans hA.symm))
        | exact Or.inr (Or.inr (hC.trans hB.symm))
    have hsmall : ∀ w : α, w ∈ ({z, c.symm z, c.symm (c.symm z)} : Finset α) := by
      intro w
      obtain ⟨n, rfl⟩ := hsingle_symm z w
      have hmem_n : ∀ m : ℕ, c.symm^[m] z ∈ ({z, c.symm z, c.symm (c.symm z)} : Finset α) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
          rcases ih with h | h | h
          · right; left; rw [h]
          · right; right; rw [h]
          · rw [h]
            rcases hper2 with hA | hA | hA
            · right; left; exact hA
            · right; left; exact (congrArg c.symm hA).trans hA
            · right; right; exact hA
      exact hmem_n n
    have hle : Fintype.card α ≤ 3 := by
      calc Fintype.card α = (Finset.univ : Finset α).card := rfl
        _ ≤ ({z, c.symm z, c.symm (c.symm z)} : Finset α).card :=
            Finset.card_le_card (fun w _ => hsmall w)
        _ ≤ 3 := by
            calc ({z, c.symm z, c.symm (c.symm z)} : Finset α).card
                ≤ ({c.symm z, c.symm (c.symm z)} : Finset α).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c.symm (c.symm z)} : Finset α).card + 1 + 1 := by
                  linarith [Finset.card_insert_le (c.symm z) {c.symm (c.symm z)}]
              _ = 3 := by simp
    omega
  exact
  { toFun := fun z =>
      if h1 : c z.1 ≠ x ∧ c z.1 ≠ y then ⟨c z.1, h1⟩
      else if h2 : c (c z.1) ≠ x ∧ c (c z.1) ≠ y then ⟨c (c z.1), h2⟩
      else ⟨c (c (c z.1)), by
        rcases h3 z.1 z.2.1 z.2.2 with ha | hb | hc
        · exact absurd ha h1
        · exact absurd hb h2
        · exact hc⟩
    invFun := fun z =>
      if h1 : c.symm z.1 ≠ x ∧ c.symm z.1 ≠ y then ⟨c.symm z.1, h1⟩
      else if h2 : c.symm (c.symm z.1) ≠ x ∧ c.symm (c.symm z.1) ≠ y then ⟨c.symm (c.symm z.1), h2⟩
      else ⟨c.symm (c.symm (c.symm z.1)), by
        rcases h3_inv z.1 z.2.1 z.2.2 with ha | hb | hc
        · exact absurd ha h1
        · exact absurd hb h2
        · exact hc⟩
    left_inv := fun z => by
      ext; dsimp
      by_cases h1 : c z.1 ≠ x ∧ c z.1 ≠ y
      · simp [h1, Equiv.symm_apply_apply, z.2.1, z.2.2]
      · by_cases h2 : c (c z.1) ≠ x ∧ c (c z.1) ≠ y
        · simp [h1, h2, Equiv.symm_apply_apply, z.2.1, z.2.2]
        · simp [h1, h2, Equiv.symm_apply_apply, z.2.1, z.2.2]
    right_inv := fun z => by
      ext; dsimp
      by_cases h1 : c.symm z.1 ≠ x ∧ c.symm z.1 ≠ y
      · simp [h1, Equiv.apply_symm_apply, z.2.1, z.2.2]
      · by_cases h2 : c.symm (c.symm z.1) ≠ x ∧ c.symm (c.symm z.1) ≠ y
        · simp [h1, h2, Equiv.apply_symm_apply, z.2.1, z.2.2]
        · simp [h1, h2, Equiv.apply_symm_apply, z.2.1, z.2.2] }

lemma firstReturn2_isSingleCycle {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (x y : α) (hxy : x ≠ y) (hcard : 4 ≤ Fintype.card α) :
    IsSingleCycle (firstReturn2 c hsingle x y hxy hcard) := by
  set c' := firstReturn2 c hsingle x y hxy hcard
  have hstep : ∀ z : {z : α // z ≠ x ∧ z ≠ y},
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ (c' z).1 = c^[k] z.1 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → c^[j] z.1 = x ∨ c^[j] z.1 = y := by
    intro z
    dsimp [c', firstReturn2]
    split_ifs with h1 h2
    · exact ⟨1, le_rfl, by omega, rfl, fun j hj1 hj2 => by omega⟩
    · refine ⟨2, by omega, by omega, rfl, fun j hj1 hj2 => ?_⟩
      have hj : j = 1 := by omega
      subst hj; dsimp; by_contra h; push_neg at h; exact h1 h
    · refine ⟨3, by omega, by omega, rfl, fun j hj1 hj2 => ?_⟩
      have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · dsimp; by_contra h; push_neg at h; exact h1 h
      · dsimp; by_contra h; push_neg at h; exact h2 h
  -- Strong induction on n: if c^[n] a.1 = b.1 then ∃ m, c'^[m] a = b
  have hind : ∀ (n : ℕ) (a b : {z : α // z ≠ x ∧ z ≠ y}), c^[n] a.1 = b.1 →
      ∃ m : ℕ, c'^[m] a = b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hnab
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, Subtype.ext hnab⟩
      · obtain ⟨k, hk1, _, hca, hskip⟩ := hstep a
        have hkn : k ≤ n := by
          by_contra hlt
          push_neg at hlt
          have hbad := hskip n (by omega) hlt
          rw [hnab] at hbad
          rcases hbad with hbx | hby
          · exact b.2.1 hbx
          · exact b.2.2 hby
        have hrem : c^[n - k] (c' a).1 = b.1 := by
          rw [hca, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnab]
        obtain ⟨m, hm⟩ := ih (n - k) (by omega) (c' a) b hrem
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro a b
  obtain ⟨n, hn⟩ := hsingle a.1 b.1
  exact hind n a b hn

end RibbonMerge

/-! ### Part 2B: Move 1 — Cycle Merging and Reduction to Single-Cycle Ribbon -/

section RibbonMergeStep

lemma isSingleCycle_of_firstReturn {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (P : α → Prop) (c' : Equiv.Perm { z : α // P z })
    (hstep : ∀ z : { z : α // P z }, ∃ k : ℕ, 1 ≤ k ∧ (c' z).1 = c^[k] z.1 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] z.1)) :
    IsSingleCycle c' := by
  have hind : ∀ (n : ℕ) (a b : { z : α // P z }), c^[n] a.1 = b.1 →
      ∃ m : ℕ, c'^[m] a = b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hnab
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, Subtype.ext hnab⟩
      · obtain ⟨k, hk1, hca, hskip⟩ := hstep a
        have hkn : k ≤ n := by
          by_contra hlt
          have hlt' : n < k := by omega
          exact hskip n (by omega) hlt' (hnab ▸ b.2)
        have hrem : c^[n - k] (c' a).1 = b.1 := by
          rw [hca, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnab]
        obtain ⟨m, hm⟩ := ih (n - k) (by omega) (c' a) b hrem
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro a b
  obtain ⟨n, hn⟩ := hsingle a.1 b.1
  exact hind n a b hn

lemma firstReturn2_val {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (x y : α) (hxy : x ≠ y) (hcard : 4 ≤ Fintype.card α)
    (z : { z : α // z ≠ x ∧ z ≠ y }) :
    (firstReturn2 c hsingle x y hxy hcard z).1 =
      if c z.1 ≠ x ∧ c z.1 ≠ y then c z.1
      else if c (c z.1) ≠ x ∧ c (c z.1) ≠ y then c (c z.1)
      else c (c (c z.1)) := by
  dsimp [firstReturn2]
  split_ifs <;> rfl

lemma ribbon_merge_step {α : Type u} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x)
    (hsingle : IsSingleCycle (p.trans σ)) (hV : 2 ≤ numCycles σ)
    (hcard : 4 ≤ Fintype.card α) :
    ∃ (α' : Type u) (_ : Fintype α') (_ : DecidableEq α') (p' σ' : Equiv.Perm α'),
      Fintype.card α' + 2 = Fintype.card α ∧
      numCycles σ' + 1 = numCycles σ ∧
      (∀ z, p' (p' z) = z) ∧ (∀ z, p' z ≠ z) ∧
      IsSingleCycle (p'.trans σ') ∧
      Nonempty (RibbonGroup p σ ≃* RibbonGroup p' σ') := by
  classical
  obtain ⟨x, hx_not_orb⟩ := exists_cross_edge_of_two_le_numCycles p σ hsingle hV
  have hpx_ne : x ≠ p x := (hp_fix x).symm
  let α' := { z : α // z ≠ x ∧ z ≠ p x }
  let p' : Equiv.Perm α' :=
    { toFun := fun z => ⟨p z.1, fun h => z.2.2 (by rw [← hp_inv z.1, h]),
                                fun h => z.2.1 (by rw [← hp_inv z.1, h, hp_inv])⟩
      invFun := fun z => ⟨p z.1, fun h => z.2.2 (by rw [← hp_inv z.1, h]),
                                 fun h => z.2.1 (by rw [← hp_inv z.1, h, hp_inv])⟩
      left_inv := fun z => Subtype.ext (hp_inv z.1)
      right_inv := fun z => Subtype.ext (hp_inv z.1) }
  let c := p.trans σ
  let c' := firstReturn2 c hsingle x (p x) hpx_ne hcard
  let σ' : Equiv.Perm α' := p'.trans c'
  have hcard' : Fintype.card α' + 2 = Fintype.card α := by
    have h1 : Fintype.card α' = (Finset.univ.filter fun z : α => z ≠ x ∧ z ≠ p x).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun z : α => z ≠ x ∧ z ≠ p x) = (Finset.univ : Finset α) \ {x, p x} := by
      ext z; simp [not_or]
    have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, p x} : Finset α))
    rw [Finset.card_pair hpx_ne] at h3
    rw [h1, h2]; simpa using h3
  have hp'_inv : ∀ z : α', p' (p' z) = z := fun z => Subtype.ext (hp_inv z.1)
  have hp'_fix : ∀ z : α', p' z ≠ z := fun z h => hp_fix z.1 (congrArg Subtype.val h)
  have hc'_single : IsSingleCycle (p'.trans σ') := by
    have heq : p'.trans σ' = c' := by
      ext z; dsimp [σ']; rw [hp'_inv]
    rw [heq]
    exact firstReturn2_isSingleCycle c hsingle x (p x) hpx_ne hcard
  -- Basic facts about σ x and σ (p x)
  have hσx_ne_px : σ x ≠ p x := fun h => hx_not_orb (mem_orbitFinset.mpr ⟨1, h⟩)
  have hσpx_ne_x : σ (p x) ≠ x := fun h =>
    hx_not_orb (orbitFinset_symm (mem_orbitFinset.mpr ⟨1, h⟩))
  have hnot_both_fix : ¬ (σ x = x ∧ σ (p x) = p x) := by
    rintro ⟨h1, h2⟩
    have hc_inv : ∀ n : ℕ, c^[n] x = x ∨ c^[n] x = p x := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h]; dsimp [c]; exact h2
        · left; rw [h]; dsimp [c]; rw [hp_inv]; exact h1
    have hle : Fintype.card α ≤ 2 := by
      calc Fintype.card α = (Finset.univ : Finset α).card := rfl
        _ ≤ ({x, p x} : Finset α).card := Finset.card_le_card fun w _ => by
            obtain ⟨n, rfl⟩ := hsingle x w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hc_inv n
        _ = 2 := Finset.card_pair hpx_ne
    omega
  -- Clean case lemmas for σ'
  have hcpz_eq : ∀ z : α', c (p z.1) = σ z.1 := fun z => by dsimp [c]; rw [hp_inv]
  have hcx_eq : c x = σ (p x) := rfl
  have hcpx_eq : c (p x) = σ x := by dsimp [c]; rw [hp_inv]
  have hσ'_normal : ∀ z : α', σ z.1 ≠ x → σ z.1 ≠ p x → (σ' z).1 = σ z.1 := by
    intro z h1 h2
    change (c' (p' z)).1 = σ z.1
    rw [firstReturn2_val]
    change (if c (p z.1) ≠ x ∧ c (p z.1) ≠ p x then c (p z.1) else _) = σ z.1
    rw [hcpz_eq z, if_pos ⟨h1, h2⟩]
  have hσ'_to_x : ∀ z : α', σ z.1 = x →
      (σ' z).1 = if σ (p x) ≠ p x then σ (p x) else σ x := by
    intro z h1
    change (c' (p' z)).1 = _
    rw [firstReturn2_val]
    change (if c (p z.1) ≠ x ∧ c (p z.1) ≠ p x then c (p z.1)
      else if c (c (p z.1)) ≠ x ∧ c (c (p z.1)) ≠ p x then c (c (p z.1))
      else c (c (c (p z.1)))) = _
    rw [hcpz_eq z, h1]
    have hnot1 : ¬ (x ≠ x ∧ x ≠ p x) := fun h => h.1 rfl
    rw [if_neg hnot1, hcx_eq]
    by_cases hpx : σ (p x) ≠ p x
    · rw [if_pos ⟨hσpx_ne_x, hpx⟩, if_pos hpx]
    · have hpx' : σ (p x) = p x := not_not.mp hpx
      rw [if_neg (fun h => h.2 hpx'), if_neg hpx, hpx', hcpx_eq]
  have hσ'_to_px : ∀ z : α', σ z.1 = p x →
      (σ' z).1 = if σ x ≠ x then σ x else σ (p x) := by
    intro z h1
    change (c' (p' z)).1 = _
    rw [firstReturn2_val]
    change (if c (p z.1) ≠ x ∧ c (p z.1) ≠ p x then c (p z.1)
      else if c (c (p z.1)) ≠ x ∧ c (c (p z.1)) ≠ p x then c (c (p z.1))
      else c (c (c (p z.1)))) = _
    rw [hcpz_eq z, h1]
    have hnot1 : ¬ (p x ≠ x ∧ p x ≠ p x) := fun h => h.2 rfl
    rw [if_neg hnot1, hcpx_eq]
    by_cases hx : σ x ≠ x
    · rw [if_pos ⟨hx, hσx_ne_px⟩, if_pos hx]
    · have hx' : σ x = x := not_not.mp hx
      rw [if_neg (fun h => h.1 hx'), if_neg hx, hx', hcx_eq]
  -- Disjointness of σ-orbits of x and p x
  have horb_disj : Disjoint (orbitFinset σ x) (orbitFinset σ (p x)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := orbitFinset_eq_of_mem hz1
    have h2 := orbitFinset_eq_of_mem hz2
    have heq : orbitFinset σ x = orbitFinset σ (p x) := h1.trans h2.symm
    exact hx_not_orb (heq ▸ self_mem_orbitFinset σ (p x))
  -- Build lists A and B of remaining elements in orbit(x) and orbit(p x)
  set mx := Function.minimalPeriod σ x
  set mpx := Function.minimalPeriod σ (p x)
  have hmx_pos : 0 < mx := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)
  have hmpx_pos : 0 < mpx := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ (p x))
  have hper_x : σ^[mx] x = x := Function.isPeriodicPt_minimalPeriod (⇑σ) x
  have hper_px : σ^[mpx] (p x) = p x := Function.isPeriodicPt_minimalPeriod (⇑σ) (p x)
  have hmem_A : ∀ i : Fin (mx - 1), σ^[i.1 + 1] x ≠ x ∧ σ^[i.1 + 1] x ≠ p x := by
    intro i
    refine ⟨?_, ?_⟩
    · intro h
      have hlt : i.1 + 1 < mx := by omega
      have h0 : σ^[0] x = x := rfl
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x) hlt hmx_pos (h.trans h0.symm)
      omega
    · intro h
      exact hx_not_orb (mem_orbitFinset.mpr ⟨i.1 + 1, h⟩)
  have hmem_B : ∀ i : Fin (mpx - 1), σ^[i.1 + 1] (p x) ≠ x ∧ σ^[i.1 + 1] (p x) ≠ p x := by
    intro i
    refine ⟨?_, ?_⟩
    · intro h
      exact Finset.disjoint_left.mp horb_disj (self_mem_orbitFinset σ x) (mem_orbitFinset.mpr ⟨i.1 + 1, h⟩)
    · intro h
      have hlt : i.1 + 1 < mpx := by omega
      have h0 : σ^[0] (p x) = p x := rfl
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := p x) hlt hmpx_pos (h.trans h0.symm)
      omega
  let A : List α' := List.ofFn fun i : Fin (mx - 1) => ⟨σ^[i.1 + 1] x, hmem_A i⟩
  let B : List α' := List.ofFn fun i : Fin (mpx - 1) => ⟨σ^[i.1 + 1] (p x), hmem_B i⟩
  let AB : List α' := A ++ B
  have hAB_len : AB.length = (mx - 1) + (mpx - 1) := by simp [AB, A, B]
  have hAB_pos : 0 < AB.length := by
    rw [hAB_len]
    by_contra h0
    have hmx1 : mx = 1 := by omega
    have hmpx1 : mpx = 1 := by omega
    have hx1 : σ x = x := by simpa [hmx1] using hper_x
    have hpx1 : σ (p x) = p x := by simpa [hmpx1] using hper_px
    exact hnot_both_fix ⟨hx1, hpx1⟩
  -- Key property of AB: cyclic successor under σ' moves index i to (i + 1) % AB.length!
  have hAB_succ : ∀ (i : ℕ) (hi : i < AB.length),
      σ' AB[i] = AB[(i + 1) % AB.length]'(Nat.mod_lt _ hAB_pos) := by
    intro i hi
    ext
    have hAlen : A.length = mx - 1 := by simp [A]
    have hBlen : B.length = mpx - 1 := by simp [B]
    by_cases hiA : i < A.length
    · have hget : AB[i].1 = σ^[i + 1] x := by
        rw [List.getElem_append_left hiA]; simp [A]
      by_cases hlastA : i + 1 < A.length
      · have hne : σ (AB[i].1) ≠ x ∧ σ (AB[i].1) ≠ p x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          exact hmem_A ⟨i + 1, by omega⟩
        rw [hσ'_normal _ hne.1 hne.2, hget, ← Function.iterate_succ_apply' (⇑σ)]
        have hmod : (i + 1) % AB.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [List.getElem_append_left hlastA]; simp [A]
      · -- i + 1 = mx - 1, so σ (AB[i].1) = σ^[mx] x = x!
        have hi_eq : i + 1 = mx - 1 := by omega
        have hσeq : σ (AB[i].1) = x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          have : (i + 1).succ = mx := by omega
          rw [this, hper_x]
        rw [hσ'_to_x _ hσeq]
        by_cases hBne : 0 < B.length
        · have hσpx : σ (p x) ≠ p x := (hmem_B ⟨0, by omega⟩).2
          rw [if_pos hσpx]
          have hmod : (i + 1) % AB.length = A.length := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hmod]
          rw [List.getElem_append_right (le_refl _)]; simp [B]
        · -- B is empty, so mpx = 1, σ (p x) = p x, and AB.length = A.length = i + 1
          have hmpx1 : mpx = 1 := by omega
          have hσpx : σ (p x) = p x := by simpa [hmpx1] using hper_px
          rw [if_neg (not_not.mpr hσpx)]
          have hmod : (i + 1) % AB.length = 0 := by
            have : i + 1 = AB.length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod]
          rw [List.getElem_append_left (by omega)]; simp [A]
    · -- i ≥ A.length, in B
      set j := i - A.length
      have hjB : j < B.length := by omega
      have hget : AB[i].1 = σ^[j + 1] (p x) := by
        rw [List.getElem_append_right (by omega)]; simp [B, j]
      by_cases hlastB : j + 1 < B.length
      · have hne : σ (AB[i].1) ≠ x ∧ σ (AB[i].1) ≠ p x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          exact hmem_B ⟨j + 1, by omega⟩
        rw [hσ'_normal _ hne.1 hne.2, hget, ← Function.iterate_succ_apply' (⇑σ)]
        have hmod : (i + 1) % AB.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [List.getElem_append_right (by omega)]
        have : i + 1 - A.length = j + 1 := by omega
        simp [B, this]
      · -- j + 1 = mpx - 1, so σ (AB[i].1) = p x!
        have hj_eq : j + 1 = mpx - 1 := by omega
        have hσeq : σ (AB[i].1) = p x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          have : (j + 1).succ = mpx := by omega
          rw [this, hper_px]
        rw [hσ'_to_px _ hσeq]
        have hmod : (i + 1) % AB.length = 0 := by
          have : i + 1 = AB.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        by_cases hAne : 0 < A.length
        · have hσx : σ x ≠ x := (hmem_A ⟨0, by omega⟩).1
          rw [if_pos hσx, List.getElem_append_left hAne]; simp [A]
        · have hmx1 : mx = 1 := by omega
          have hσx : σ x = x := by simpa [hmx1] using hper_x
          rw [if_neg (not_not.mpr hσx), List.getElem_append_right (by omega)]
          simp [B, Nat.zero_sub]
  -- Deduce: AB is nodup and equals the full σ'-orbit of z0 := AB[0]
  let z0 : α' := AB[0]'hAB_pos
  have hAB_iter : ∀ n : ℕ, σ'^[n] z0 = AB[n % AB.length]'(Nat.mod_lt _ hAB_pos) := by
    intro n
    induction n with
    | zero => simp [z0, Nat.zero_mod]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hAB_succ (n % AB.length) (Nat.mod_lt _ hAB_pos)]
      congr 1; simp [Nat.mod_add_mod]
  have hAB_nodup : AB.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Subtype.val hij
      ext
      have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x)
        (by omega : i.1 + 1 < mx) (by omega : j.1 + 1 < mx) hval
      omega
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Subtype.val hij
      ext
      have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := p x)
        (by omega : i.1 + 1 < mpx) (by omega : j.1 + 1 < mpx) hval
      omega
    · intro a ha b hb hab
      subst hab
      rw [List.mem_ofFn] at ha hb
      rcases ha with ⟨i, hi⟩; rcases hb with ⟨j, hj⟩
      have h1 : a.1 ∈ orbitFinset σ x := by rw [← hi]; exact mem_orbitFinset.mpr ⟨i.1 + 1, rfl⟩
      have h2 : a.1 ∈ orbitFinset σ (p x) := by rw [← hj]; exact mem_orbitFinset.mpr ⟨j.1 + 1, rfl⟩
      exact Finset.disjoint_left.mp horb_disj h1 h2
  have hper_z0 : Function.minimalPeriod σ' z0 = AB.length := by
    have hper_ab : Function.IsPeriodicPt (⇑σ') AB.length z0 := by
      show σ'^[AB.length] z0 = z0
      have h1 := hAB_iter AB.length
      simp only [Nat.mod_self] at h1
      exact h1
    have hle : Function.minimalPeriod σ' z0 ≤ AB.length :=
      Function.IsPeriodicPt.minimalPeriod_le hAB_pos hper_ab
    have hpos : 0 < Function.minimalPeriod σ' z0 :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ' z0)
    by_contra hne
    have hlt : Function.minimalPeriod σ' z0 < AB.length := by omega
    have hkeq : σ'^[Function.minimalPeriod σ' z0] z0 = z0 :=
      Function.isPeriodicPt_minimalPeriod (⇑σ') z0
    have h1 := hAB_iter (Function.minimalPeriod σ' z0)
    simp only [Nat.mod_eq_of_lt hlt] at h1
    have h2 : AB[Function.minimalPeriod σ' z0]'hlt = AB[0]'hAB_pos := h1.symm.trans hkeq
    have := (List.Nodup.getElem_inj_iff hAB_nodup).mp h2
    omega
  have hAB_mem_iff : ∀ z : α', z ∈ AB ↔ z.1 ∈ orbitFinset σ x ∨ z.1 ∈ orbitFinset σ (p x) := by
    intro z
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hA | hB
      · rcases List.mem_ofFn.mp hA with ⟨i, hi⟩
        left; rw [← hi]; exact mem_orbitFinset.mpr ⟨i.1 + 1, rfl⟩
      · rcases List.mem_ofFn.mp hB with ⟨i, hi⟩
        right; rw [← hi]; exact mem_orbitFinset.mpr ⟨i.1 + 1, rfl⟩
    · rintro (hx_orb | hpx_orb)
      · obtain ⟨n, hn⟩ := mem_orbitFinset.mp hx_orb
        have hrem : σ^[n % mx] x = z.1 := by
          have hdiv : n = n % mx + (n / mx) * mx := by
            have := Nat.div_add_mod n mx; ring_nf at this ⊢; omega
          rw [← hn]
          conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul,
            Function.IsFixedPt.iterate hper_x]
        have hne0 : n % mx ≠ 0 := by
          intro h0; rw [h0] at hrem; exact z.2.1 hrem.symm
        have hlt : n % mx < mx := Nat.mod_lt n hmx_pos
        apply List.mem_append_left
        rw [List.mem_ofFn]
        refine ⟨⟨n % mx - 1, by omega⟩, Subtype.ext ?_⟩
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n % mx)] using hrem
      · obtain ⟨n, hn⟩ := mem_orbitFinset.mp hpx_orb
        have hrem : σ^[n % mpx] (p x) = z.1 := by
          have hdiv : n = n % mpx + (n / mpx) * mpx := by
            have := Nat.div_add_mod n mpx; ring_nf at this ⊢; omega
          rw [← hn]
          conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul,
            Function.IsFixedPt.iterate hper_px]
        have hne0 : n % mpx ≠ 0 := by
          intro h0; rw [h0] at hrem; exact z.2.2 hrem.symm
        have hlt : n % mpx < mpx := Nat.mod_lt n hmpx_pos
        apply List.mem_append_right
        rw [List.mem_ofFn]
        refine ⟨⟨n % mpx - 1, by omega⟩, Subtype.ext ?_⟩
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n % mpx)] using hrem
  have horb_z0 : ∀ z : α', z ∈ orbitFinset σ' z0 ↔ z ∈ AB := by
    intro z
    rw [mem_orbitFinset]
    constructor
    · rintro ⟨n, rfl⟩
      rw [hAB_iter]; exact List.getElem_mem _
    · intro hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have h1 := hAB_iter i
      simp only [Nat.mod_eq_of_lt hi] at h1
      exact ⟨i, h1⟩
  -- For any z ∉ AB, its σ'-orbit coincides with its σ-orbit!
  have houtside_iter : ∀ (z : α'), z ∉ AB → ∀ n : ℕ, (σ'^[n] z).1 = σ^[n] z.1 := by
    intro z hz n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hne : σ (σ'^[n] z).1 ≠ x ∧ σ (σ'^[n] z).1 ≠ p x := by
        rw [ih, ← Function.iterate_succ_apply' (⇑σ)]
        refine ⟨fun h => hz ((hAB_mem_iff z).mpr (Or.inl (orbitFinset_symm (mem_orbitFinset.mpr ⟨n + 1, h⟩)))),
                fun h => hz ((hAB_mem_iff z).mpr (Or.inr (orbitFinset_symm (mem_orbitFinset.mpr ⟨n + 1, h⟩))))⟩
      rw [hσ'_normal _ hne.1 hne.2, ih]
  -- Count orbits: numCycles σ' + 1 = numCycles σ
  have hnum : numCycles σ' + 1 = numCycles σ := by
    let O := Finset.univ.image (orbitFinset σ)
    let O' := Finset.univ.image (orbitFinset σ')
    let Sx := orbitFinset σ x
    let Spx := orbitFinset σ (p x)
    let Sz0 := orbitFinset σ' z0
    have hSx_ne : Sx ≠ Spx := fun h => hx_not_orb (by rw [show orbitFinset σ x = Spx from h]; exact self_mem_orbitFinset σ (p x))
    have hSx_mem : Sx ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hSpx_mem : Spx ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ (p x))
    have hSz0_mem : Sz0 ∈ O' := Finset.mem_image_of_mem _ (Finset.mem_univ z0)
    -- Map O' \ {Sz0} bijectively to O \ {Sx, Spx} via image Subtype.val!
    have hbij : (O' \ {Sz0}).image (fun T => T.image Subtype.val) = O \ {Sx, Spx} := by
      ext S
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨T, ⟨hTO', hTne⟩, rfl⟩
        rcases Finset.mem_image.mp hTO' with ⟨z, _, rfl⟩
        have hz_not : z ∉ AB := fun h => hTne (orbitFinset_eq_of_mem ((horb_z0 z).mpr h)).symm
        have himg_eq : (orbitFinset σ' z).image Subtype.val = orbitFinset σ z.1 := by
          ext w; simp only [Finset.mem_image, mem_orbitFinset]
          constructor
          · rintro ⟨u, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter z hz_not n).symm⟩
          · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] z, ⟨n, rfl⟩, houtside_iter z hz_not n⟩
        rw [himg_eq]
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z.1), ?_, ?_⟩
        · intro heq; exact hz_not ((hAB_mem_iff z).mpr (Or.inl (by dsimp [Sx] at heq; rw [← heq]; exact self_mem_orbitFinset σ z.1)))
        · intro heq; exact hz_not ((hAB_mem_iff z).mpr (Or.inr (by dsimp [Spx] at heq; rw [← heq]; exact self_mem_orbitFinset σ z.1)))
      · rintro ⟨hSO, hne1, hne2⟩
        rcases Finset.mem_image.mp hSO with ⟨w, _, rfl⟩
        have hw_x : w ∉ Sx := fun h => hne1 (orbitFinset_eq_of_mem h).symm
        have hw_px : w ∉ Spx := fun h => hne2 (orbitFinset_eq_of_mem h).symm
        have hw_mem : w ≠ x ∧ w ≠ p x :=
          ⟨fun h => hw_x (h ▸ self_mem_orbitFinset σ x), fun h => hw_px (h ▸ self_mem_orbitFinset σ (p x))⟩
        let z : α' := ⟨w, hw_mem⟩
        have hz_not : z ∉ AB := fun h => by
          rcases (hAB_mem_iff z).mp h with h1 | h2
          · exact hw_x h1
          · exact hw_px h2
        refine ⟨orbitFinset σ' z, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩, ?_⟩
        · intro heq; exact hz_not ((horb_z0 z).mp (by dsimp [Sz0] at heq; rw [← heq]; exact self_mem_orbitFinset σ' z))
        · ext u; simp only [Finset.mem_image, mem_orbitFinset]
          constructor
          · rintro ⟨v, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter z hz_not n).symm⟩
          · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] z, ⟨n, rfl⟩, houtside_iter z hz_not n⟩
    have hcard_eq : (O' \ {Sz0}).card = (O \ {Sx, Spx}).card := by
      rw [← hbij, Finset.card_image_of_injective]
      intro T1 T2 h
      ext z
      have h1 := Finset.ext_iff.mp h z.1
      simp only [Finset.mem_image] at h1
      constructor
      · intro hz; obtain ⟨u, hu, heq⟩ := h1.mp ⟨z, hz, rfl⟩; exact (Subtype.ext heq) ▸ hu
      · intro hz; obtain ⟨u, hu, heq⟩ := h1.mpr ⟨z, hz, rfl⟩; exact (Subtype.ext heq) ▸ hu
    have h1 : (O' \ {Sz0}).card + 1 = O'.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hSz0_mem)
      simpa using this
    have h2 : (O \ {Sx, Spx}).card + 2 = O.card := by
      have hsub : ({Sx, Spx} : Finset _) ⊆ O := by
        intro T hT; rcases Finset.mem_insert.mp hT with rfl | hT2
        · exact hSx_mem
        · rw [Finset.mem_singleton] at hT2; exact hT2 ▸ hSpx_mem
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hSx_ne] at this; exact this
    change O'.card + 1 = O.card
    omega
  -- Construct the MulEquiv : RibbonGroup p σ ≃* RibbonGroup p' σ'
  let prodA' : RibbonGroup p' σ' := (A.map PresentedGroup.of).prod
  let prodB' : RibbonGroup p' σ' := (B.map PresentedGroup.of).prod
  have hAB_rel' : prodA' * prodB' = 1 := by
    have hcw : PresentedGroup.mk (ribbonRels p' σ') (cycleWord σ' z0) = 1 :=
      PresentedGroup.one_of_mem (Or.inr ⟨z0, rfl⟩)
    have hcw_eq : PresentedGroup.mk (ribbonRels p' σ') (cycleWord σ' z0) = prodA' * prodB' := by
      dsimp only [cycleWord, prodA', prodB']
      rw [map_list_prod, List.map_ofFn, ← List.prod_append, ← List.map_append]
      congr 1
      apply List.ext_getElem
      · simp [hper_z0, AB]
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_def]
        have hlt : i < AB.length := by simpa [AB] using h2
        have h1' := hAB_iter i
        simp only [Nat.mod_eq_of_lt hlt] at h1'
        rw [h1']; rfl
    rw [← hcw_eq, hcw]
  -- Forward map f : α → RibbonGroup p' σ'
  let f : α → RibbonGroup p' σ' := fun w =>
    if h1 : w = x then prodA'⁻¹
    else if h2 : w = p x then prodA'
    else PresentedGroup.of ⟨w, h1, h2⟩
  have hf_rels : ∀ r ∈ ribbonRels p σ, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [map_mul, show FreeGroup.lift f (FreeGroup.of k) = f k by simp,
          show FreeGroup.lift f (FreeGroup.of (p k)) = f (p k) by simp]
      by_cases hkx : k = x
      · subst hkx; simp [f, hpx_ne.symm]
      · by_cases hkpx : k = p x
        · subst hkpx; simp [f, hp_inv, hpx_ne.symm]
        · have hpkx : p k ≠ x := fun h => hkpx (by rw [← hp_inv k, h])
          have hpkpx : p k ≠ p x := fun h => hkx (by rw [← hp_inv k, h, hp_inv])
          simp only [f, dif_neg hkx, dif_neg hkpx, dif_neg hpkx, dif_neg hpkpx]
          have hpair : PresentedGroup.mk (ribbonRels p' σ')
              (FreeGroup.of ⟨k, hkx, hkpx⟩ * FreeGroup.of (p' ⟨k, hkx, hkpx⟩)) = 1 :=
            PresentedGroup.one_of_mem (Or.inl ⟨⟨k, hkx, hkpx⟩, rfl⟩)
          rw [map_mul] at hpair
          exact hpair
    · by_cases hkx : k ∈ orbitFinset σ x
      · obtain ⟨n, rfl⟩ := mem_orbitFinset.mp hkx
        apply cycleWord_map_iterate_eq_one
        unfold cycleWord
        rw [map_list_prod, List.map_ofFn]
        have hsplit : (List.ofFn ((FreeGroup.lift f ∘ fun i : Fin mx => FreeGroup.of (σ^[i.1] x)))) =
            f x :: A.map PresentedGroup.of := by
          apply List.ext_getElem
          · simp [A]; omega
          · intro i h1 h2
            cases i with
            | zero =>
              simp only [List.getElem_ofFn, List.getElem_cons_zero, Function.comp_def,
                Function.iterate_zero_apply]
              exact show FreeGroup.lift f (FreeGroup.of x) = f x by simp
            | succ i =>
              simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map, Function.comp_def]
              rw [show FreeGroup.lift f (FreeGroup.of (σ^[i + 1] x)) = f (σ^[i + 1] x) by simp]
              have hi_lt : i < mx - 1 := by simp [A] at h2; omega
              have hne := hmem_A ⟨i, hi_lt⟩
              simp only [f, dif_neg hne.1, dif_neg hne.2, A, List.getElem_ofFn]
        rw [hsplit, List.prod_cons]
        simp [f, prodA']
      · by_cases hkpx : k ∈ orbitFinset σ (p x)
        · obtain ⟨n, rfl⟩ := mem_orbitFinset.mp hkpx
          apply cycleWord_map_iterate_eq_one
          unfold cycleWord
          rw [map_list_prod, List.map_ofFn]
          have hsplit : (List.ofFn ((FreeGroup.lift f ∘ fun i : Fin mpx => FreeGroup.of (σ^[i.1] (p x))))) =
              f (p x) :: B.map PresentedGroup.of := by
            apply List.ext_getElem
            · simp [B]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_ofFn, List.getElem_cons_zero, Function.comp_def,
                  Function.iterate_zero_apply]
                exact show FreeGroup.lift f (FreeGroup.of (p x)) = f (p x) by simp
              | succ i =>
                simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map, Function.comp_def]
                rw [show FreeGroup.lift f (FreeGroup.of (σ^[i + 1] (p x))) = f (σ^[i + 1] (p x)) by simp]
                have hi_lt : i < mpx - 1 := by simp [B] at h2; omega
                have hne := hmem_B ⟨i, hi_lt⟩
                simp only [f, dif_neg hne.1, dif_neg hne.2, B, List.getElem_ofFn]
          rw [hsplit, List.prod_cons]
          simp only [f, dif_neg hpx_ne.symm, dif_pos rfl]
          exact hAB_rel'
        · have hk_mem : k ≠ x ∧ k ≠ p x :=
            ⟨fun h => hkx (h ▸ self_mem_orbitFinset σ x), fun h => hkpx (h ▸ self_mem_orbitFinset σ (p x))⟩
          let kz : α' := ⟨k, hk_mem⟩
          have hkz_not : kz ∉ AB := fun h => by
            rcases (hAB_mem_iff kz).mp h with h1 | h2
            · exact hkx h1
            · exact hkpx h2
          have hper_eq : Function.minimalPeriod σ' kz = Function.minimalPeriod σ k := by
            rw [minimalPeriod_eq_card_orbitFinset, minimalPeriod_eq_card_orbitFinset]
            have himg : (orbitFinset σ' kz).image Subtype.val = orbitFinset σ k := by
              ext w; simp only [Finset.mem_image, mem_orbitFinset]
              constructor
              · rintro ⟨u, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter kz hkz_not n).symm⟩
              · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] kz, ⟨n, rfl⟩, houtside_iter kz hkz_not n⟩
            rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
          have hcw' : PresentedGroup.mk (ribbonRels p' σ') (cycleWord σ' kz) = 1 :=
            PresentedGroup.one_of_mem (Or.inr ⟨kz, rfl⟩)
          rw [← hcw']
          unfold cycleWord
          rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
          congr 1
          apply List.ext_getElem
          · simp [hper_eq]
          · intro i h1 h2
            simp only [List.getElem_ofFn, Function.comp_def]
            rw [show FreeGroup.lift f (FreeGroup.of (σ^[i] k)) = f (σ^[i] k) by simp]
            have hi_eq := houtside_iter kz hkz_not i
            rw [← hi_eq]
            simp only [f, dif_neg (σ'^[i] kz).2.1, dif_neg (σ'^[i] kz).2.2]
            rfl
  -- Backward map g : α' → RibbonGroup p σ
  let g : α' → RibbonGroup p σ := fun z => PresentedGroup.of z.1
  have hg_rels : ∀ r ∈ ribbonRels p' σ', FreeGroup.lift g r = 1 := by
    intro r hr
    rcases hr with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [map_mul, show FreeGroup.lift g (FreeGroup.of z) = g z by simp,
          show FreeGroup.lift g (FreeGroup.of (p' z)) = g (p' z) by simp]
      have hpair : PresentedGroup.mk (ribbonRels p σ) (FreeGroup.of z.1 * FreeGroup.of (p z.1)) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨z.1, rfl⟩)
      rw [map_mul] at hpair
      exact hpair
    · by_cases hzAB : z ∈ AB
      · obtain ⟨n, rfl⟩ := mem_orbitFinset.mp ((horb_z0 z).mpr hzAB)
        apply cycleWord_map_iterate_eq_one
        have hcw_x : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨x, rfl⟩)
        have hcw_px : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ (p x)) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨p x, rfl⟩)
        have hpair_x : (PresentedGroup.of x : RibbonGroup p σ) * PresentedGroup.of (p x) = 1 := by
          have hp := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inl ⟨x, rfl⟩)
          rw [map_mul] at hp; exact hp
        have hsplitA : (PresentedGroup.of x : RibbonGroup p σ) * (A.map g).prod = 1 := by
          rw [← hcw_x]
          unfold cycleWord
          rw [map_list_prod]
          have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
              (List.ofFn fun i : Fin mx => FreeGroup.of (σ^[i.1] x)) =
              PresentedGroup.of x :: A.map g := by
            apply List.ext_getElem
            · simp [A]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                  Function.iterate_zero_apply]
                rfl
              | succ i =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, A, g]
                rfl
          rw [hlist, List.prod_cons]
        have hsplitB : (PresentedGroup.of (p x) : RibbonGroup p σ) * (B.map g).prod = 1 := by
          rw [← hcw_px]
          unfold cycleWord
          rw [map_list_prod]
          have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
              (List.ofFn fun i : Fin mpx => FreeGroup.of (σ^[i.1] (p x))) =
              PresentedGroup.of (p x) :: B.map g := by
            apply List.ext_getElem
            · simp [B]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                  Function.iterate_zero_apply]
                rfl
              | succ i =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, B, g]
                rfl
          rw [hlist, List.prod_cons]
        have hval : FreeGroup.lift g (cycleWord σ' z0) = (A.map g).prod * (B.map g).prod := by
          unfold cycleWord
          rw [map_list_prod, List.map_ofFn, ← List.prod_append, ← List.map_append]
          congr 1
          apply List.ext_getElem
          · simp [hper_z0, AB]
          · intro i h1 h2
            simp only [List.getElem_ofFn, List.getElem_map, Function.comp_def]
            have hlt : i < AB.length := by simpa [AB] using h2
            have h1' := hAB_iter i
            simp only [Nat.mod_eq_of_lt hlt] at h1'
            rw [show FreeGroup.lift g (FreeGroup.of (σ'^[i] z0)) = g (σ'^[i] z0) by simp, h1']
        rw [hval]
        have hA_eq : (A.map g).prod = (PresentedGroup.of x : RibbonGroup p σ)⁻¹ :=
          eq_inv_of_mul_eq_one_right hsplitA
        have hB_eq : (B.map g).prod = (PresentedGroup.of (p x) : RibbonGroup p σ)⁻¹ :=
          eq_inv_of_mul_eq_one_right hsplitB
        have hpx_eq : (PresentedGroup.of (p x) : RibbonGroup p σ) = (PresentedGroup.of x)⁻¹ :=
          eq_inv_of_mul_eq_one_right hpair_x
        rw [hA_eq, hB_eq, hpx_eq, inv_inv, inv_mul_cancel]
      · have hper_eq : Function.minimalPeriod σ' z = Function.minimalPeriod σ z.1 := by
          rw [minimalPeriod_eq_card_orbitFinset, minimalPeriod_eq_card_orbitFinset]
          have himg : (orbitFinset σ' z).image Subtype.val = orbitFinset σ z.1 := by
            ext w; simp only [Finset.mem_image, mem_orbitFinset]
            constructor
            · rintro ⟨u, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter z hzAB n).symm⟩
            · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] z, ⟨n, rfl⟩, houtside_iter z hzAB n⟩
          rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
        have hcw : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ z.1) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨z.1, rfl⟩)
        rw [← hcw]
        unfold cycleWord
        rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [hper_eq]
        · intro i h1 h2
          simp only [List.getElem_ofFn, Function.comp_def]
          rw [show FreeGroup.lift g (FreeGroup.of (σ'^[i] z)) = PresentedGroup.of (σ'^[i] z).1 by simp [g],
              houtside_iter z hzAB i]
          rfl
  let φ : RibbonGroup p σ →* RibbonGroup p' σ' := PresentedGroup.toGroup hf_rels
  let ψ : RibbonGroup p' σ' →* RibbonGroup p σ := PresentedGroup.toGroup hg_rels
  have hψφ : ∀ u : RibbonGroup p σ, ψ (φ u) = u := by
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro w
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, PresentedGroup.toGroup.of]
      by_cases hwx : w = x
      · rw [hwx]
        simp only [f, dif_pos rfl, map_inv, prodA', map_list_prod, List.map_map]
        have hmap : (A.map (ψ ∘ PresentedGroup.of)) = A.map g := by
          apply List.map_congr_left
          intro a _; exact PresentedGroup.toGroup.of hg_rels
        rw [hmap]
        have hcw_x : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨x, rfl⟩)
        have hsplitA : (PresentedGroup.of x : RibbonGroup p σ) * (A.map g).prod = 1 := by
          rw [← hcw_x]
          unfold cycleWord
          rw [map_list_prod]
          have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
              (List.ofFn fun i : Fin mx => FreeGroup.of (σ^[i.1] x)) =
              PresentedGroup.of x :: A.map g := by
            apply List.ext_getElem
            · simp [A]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                  Function.iterate_zero_apply]
                rfl
              | succ i =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, A, g]
                rfl
          rw [hlist, List.prod_cons]
        exact inv_eq_of_mul_eq_one_left hsplitA
      · by_cases hwpx : w = p x
        · rw [hwpx]
          simp only [f, dif_neg hpx_ne.symm, dif_pos rfl]
          change ψ ((A.map PresentedGroup.of).prod) = _
          rw [map_list_prod, List.map_map]
          have hmap : (A.map (ψ ∘ PresentedGroup.of)) = A.map g := by
            apply List.map_congr_left
            intro a _; exact PresentedGroup.toGroup.of hg_rels
          rw [hmap]
          have hcw_x : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x) = 1 :=
            PresentedGroup.one_of_mem (Or.inr ⟨x, rfl⟩)
          have hpair_x : (PresentedGroup.of x : RibbonGroup p σ) * PresentedGroup.of (p x) = 1 := by
            have hp := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inl ⟨x, rfl⟩)
            rw [map_mul] at hp; exact hp
          have hsplitA : (PresentedGroup.of x : RibbonGroup p σ) * (A.map g).prod = 1 := by
            rw [← hcw_x]
            unfold cycleWord
            rw [map_list_prod]
            have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
                (List.ofFn fun i : Fin mx => FreeGroup.of (σ^[i.1] x)) =
                PresentedGroup.of x :: A.map g := by
              apply List.ext_getElem
              · simp [A]; omega
              · intro i h1 h2
                cases i with
                | zero =>
                  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                    Function.iterate_zero_apply]
                  rfl
                | succ i =>
                  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, A, g]
                  rfl
            rw [hlist, List.prod_cons]
          exact mul_left_cancel (hsplitA.trans hpair_x.symm)
        · simp only [f, dif_neg hwx, dif_neg hwpx]
          exact PresentedGroup.toGroup.of hg_rels
    exact fun u => DFunLike.congr_fun hcomp u
  have hφψ : ∀ u : RibbonGroup p' σ', φ (ψ u) = u := by
    have hcomp : φ.comp ψ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro z
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, PresentedGroup.toGroup.of, g,
        φ, PresentedGroup.toGroup.of, f, dif_neg z.2.1, dif_neg z.2.2]
      rfl
    exact fun u => DFunLike.congr_fun hcomp u
  exact ⟨α', inferInstance, inferInstance, p', σ', hcard', hnum, hp'_inv, hp'_fix, hc'_single,
    ⟨{ toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ, map_mul' := fun a b => φ.map_mul a b }⟩⟩

end RibbonMergeStep


section Brahana
abbrev surfaceRelator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g =>
    let a := FreeGroup.of (i, false)
    let b := FreeGroup.of (i, true)
    a * b * a⁻¹ * b⁻¹).prod

def evalLit {ι : Type*} (x : ι × Bool) : FreeGroup ι :=
  if x.2 then (FreeGroup.of x.1)⁻¹ else FreeGroup.of x.1

def evalWord {ι : Type*} (W : List (ι × Bool)) : FreeGroup ι :=
  (W.map evalLit).prod

def flipLit {ι : Type*} : Equiv.Perm (ι × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by rcases x with ⟨i, b⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨i, b⟩; cases b <;> rfl

lemma evalWord_append {ι : Type*} (L₁ L₂ : List (ι × Bool)) :
    evalWord (L₁ ++ L₂) = evalWord L₁ * evalWord L₂ := by
  simp [evalWord]

lemma list_take_one_drop {β : Type*} (L : List β) (k : ℕ) (hk : k < L.length) :
    (L.drop k).take 1 = [L[k]'hk] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi0 : i = 0 := by simp at h2; omega
    subst hi0
    simp

/-- Cyclic successor in a nodup exhaustive list `W` on a finite type `β`. -/
def listNext {β : Type*} [DecidableEq β] (W : List β) (hnd : W.Nodup) (hmem : ∀ x, x ∈ W) :
    Equiv.Perm β :=
  if h0 : W.length = 0 then Equiv.refl β
  else
  have hpos : 0 < W.length := Nat.pos_of_ne_zero h0
  { toFun := fun x => W[(W.idxOf x + 1) % W.length]'(Nat.mod_lt _ hpos)
    invFun := fun x => W[(W.idxOf x + (W.length - 1)) % W.length]'(Nat.mod_lt _ hpos)
    left_inv := fun x => by
      dsimp only
      have hx : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem x)
      have hidx : (W.idxOf (W[(W.idxOf x + 1) % W.length]'(Nat.mod_lt _ hpos)) + (W.length - 1)) % W.length = W.idxOf x := by
        rw [List.Nodup.idxOf_getElem hnd, Nat.mod_add_mod]
        have : W.idxOf x + 1 + (W.length - 1) = W.idxOf x + W.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      simp only [hidx, List.getElem_idxOf]
    right_inv := fun x => by
      dsimp only
      have hx : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem x)
      have hidx : (W.idxOf (W[(W.idxOf x + (W.length - 1)) % W.length]'(Nat.mod_lt _ hpos)) + 1) % W.length = W.idxOf x := by
        rw [List.Nodup.idxOf_getElem hnd, Nat.mod_add_mod]
        have : W.idxOf x + (W.length - 1) + 1 = W.idxOf x + W.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      simp only [hidx, List.getElem_idxOf] }

def wordCorner {ι : Type*} [DecidableEq ι] (W : List (ι × Bool))
    (hnd : W.Nodup) (hmem : ∀ x, x ∈ W) : Equiv.Perm (ι × Bool) :=
  flipLit.trans (listNext W hnd hmem)

lemma listNext_getElem {β : Type*} [DecidableEq β] (W : List β) (hnd : W.Nodup)
    (hmem : ∀ x, x ∈ W) (i : ℕ) (hi : i < W.length) :
    listNext W hnd hmem (W[i]'hi) = W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
  have hne : W.length ≠ 0 := by omega
  unfold listNext
  rw [dif_neg hne]
  dsimp only
  simp [List.Nodup.idxOf_getElem hnd]

lemma listNext_rotate {β : Type*} [DecidableEq β] (L₁ L₂ : List β)
    (hnd : (L₁ ++ L₂).Nodup) (hmem : ∀ x, x ∈ L₁ ++ L₂)
    (hnd' : (L₂ ++ L₁).Nodup) (hmem' : ∀ x, x ∈ L₂ ++ L₁) :
    listNext (L₂ ++ L₁) hnd' hmem' = listNext (L₁ ++ L₂) hnd hmem := by
  ext x
  by_cases h0 : (L₁ ++ L₂).length = 0
  · have h0' : (L₂ ++ L₁).length = 0 := by simp at h0 ⊢; exact ⟨h0.2, h0.1⟩
    simp [listNext, h0, h0']
  · have hpos : 0 < (L₁ ++ L₂).length := Nat.pos_of_ne_zero h0
    have hlen12 : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
    have hlen21 : (L₂ ++ L₁).length = L₂.length + L₁.length := List.length_append
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem x)
    rw [listNext_getElem (L₁ ++ L₂) hnd hmem i hi]
    by_cases hi1 : i < L₁.length
    · have hi2 : L₂.length + i < (L₂ ++ L₁).length := by omega
      have heq : (L₁ ++ L₂)[i]'hi = (L₂ ++ L₁)[L₂.length + i]'hi2 := by
        rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
        congr 1; omega
      rw [heq, listNext_getElem (L₂ ++ L₁) hnd' hmem' (L₂.length + i) hi2]
      by_cases hi1' : i + 1 < L₁.length
      · have hmod1 : (L₂.length + i + 1) % (L₂ ++ L₁).length = L₂.length + (i + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have hmod2 : (i + 1) % (L₁ ++ L₂).length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1, hmod2]
        rw [List.getElem_append_right (by omega), List.getElem_append_left hi1']
        congr 1; omega
      · have hieq : i + 1 = L₁.length := by omega
        have hmod1 : (L₂.length + i + 1) % (L₂ ++ L₁).length = 0 := by
          have : L₂.length + i + 1 = (L₂ ++ L₁).length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod1]
        by_cases hL2 : 0 < L₂.length
        · have hmod2 : (i + 1) % (L₁ ++ L₂).length = L₁.length := by
            rw [hieq]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod2]
          rw [List.getElem_append_left hL2, List.getElem_append_right (le_refl _)]
          simp
        · have hL20 : L₂.length = 0 := by omega
          have hmod2 : (i + 1) % (L₁ ++ L₂).length = 0 := by
            have : i + 1 = (L₁ ++ L₂).length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod2]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          simp [hL20]
    · set j := i - L₁.length
      have hj : j < L₂.length := by omega
      have hj2 : j < (L₂ ++ L₁).length := by omega
      have heq : (L₁ ++ L₂)[i]'hi = (L₂ ++ L₁)[j]'hj2 := by
        rw [List.getElem_append_right (by omega), List.getElem_append_left hj]
      rw [heq, listNext_getElem (L₂ ++ L₁) hnd' hmem' j hj2]
      by_cases hj' : j + 1 < L₂.length
      · have hmod1 : (j + 1) % (L₂ ++ L₁).length = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (i + 1) % (L₁ ++ L₂).length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1, hmod2]
        rw [List.getElem_append_left hj', List.getElem_append_right (by omega)]
        congr 1; omega
      · have hjeq : j + 1 = L₂.length := by omega
        have hmod2 : (i + 1) % (L₁ ++ L₂).length = 0 := by
          have : i + 1 = (L₁ ++ L₂).length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod2]
        by_cases hL1 : 0 < L₁.length
        · have hmod1 : (j + 1) % (L₂ ++ L₁).length = L₂.length := by
            rw [hjeq]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod1]
          rw [List.getElem_append_right (le_refl _), List.getElem_append_left hL1]
          simp
        · have hL10 : L₁.length = 0 := by omega
          have hmod1 : (j + 1) % (L₂ ++ L₁).length = 0 := by
            have : j + 1 = (L₂ ++ L₁).length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod1]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp [hL10]

lemma exists_linked_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h2 : 2 ≤ Fintype.card ι) (W : List (ι × Bool))
    (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hnopin : ∀ x : ι × Bool, listNext W hnd hmem x ≠ flipLit x) :
    ∃ (a b : ι) (sa sb : Bool) (U V X Y : List (ι × Bool)) (P Q : List (ι × Bool)),
      a ≠ b ∧ W = P ++ Q ∧
      Q ++ P = [(a, sa)] ++ U ++ [(b, sb)] ++ V ++ [(a, !sa)] ++ X ++ [(b, !sb)] ++ Y := by
  have hlen : W.length = 2 * Fintype.card ι := by
    have h1 : W.toFinset.card = W.length := List.toFinset_card_of_nodup hnd
    have h2' : W.toFinset = Finset.univ := by ext x; simp [hmem x]
    rw [← h1, h2', Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hpos : 0 < W.length := by omega
  let cdist : ι × Bool → ℕ := fun x =>
    (W.idxOf (flipLit x) + W.length - W.idxOf x) % W.length
  have hcdist_ge2 : ∀ x : ι × Bool, 2 ≤ cdist x := by
    intro x
    have hx : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem x)
    have hfx : W.idxOf (flipLit x) < W.length := List.idxOf_lt_length_iff.mpr (hmem (flipLit x))
    have hne : W.idxOf (flipLit x) ≠ W.idxOf x := by
      intro heq
      have h1 : flipLit x = x := by
        have hg1 : W[W.idxOf (flipLit x)]'hfx = flipLit x := List.getElem_idxOf hfx
        have hg2 : W[W.idxOf x]'hx = x := List.getElem_idxOf hx
        calc flipLit x = W[W.idxOf (flipLit x)]'hfx := hg1.symm
          _ = W[W.idxOf x]'hx := by congr 1
          _ = x := hg2
      rcases x with ⟨i, b⟩; cases b <;> simp [flipLit] at h1
    have hne0 : cdist x ≠ 0 := by
      intro h0
      dsimp [cdist] at h0
      by_cases hlt : W.idxOf x ≤ W.idxOf (flipLit x)
      · have : (W.idxOf (flipLit x) + W.length - W.idxOf x) % W.length = W.idxOf (flipLit x) - W.idxOf x := by
          have hsub : W.idxOf (flipLit x) + W.length - W.idxOf x = (W.idxOf (flipLit x) - W.idxOf x) + W.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    have hne1 : cdist x ≠ 1 := by
      intro h1
      dsimp [cdist] at h1
      have hnext : (W.idxOf x + 1) % W.length = W.idxOf (flipLit x) := by
        by_cases hlt : W.idxOf x ≤ W.idxOf (flipLit x)
        · have : (W.idxOf (flipLit x) + W.length - W.idxOf x) % W.length = W.idxOf (flipLit x) - W.idxOf x := by
            have hsub : W.idxOf (flipLit x) + W.length - W.idxOf x = (W.idxOf (flipLit x) - W.idxOf x) + W.length := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : W.idxOf x + 1 = W.length ∧ W.idxOf (flipLit x) = 0 := by omega
          rw [this.1, this.2, Nat.mod_self]
      have hbad : listNext W hnd hmem x = flipLit x := by
        have hget : W[W.idxOf x]'hx = x := List.getElem_idxOf hx
        conv_lhs => rw [← hget]
        rw [listNext_getElem W hnd hmem (W.idxOf x) hx]
        simp only [hnext, List.getElem_idxOf]
      exact hnopin x hbad
    omega
  have hne_univ : (Finset.univ : Finset (ι × Bool)).Nonempty := by
    have : 0 < Fintype.card (ι × Bool) := by simp; omega
    exact Fintype.card_pos_iff.mp this |> fun ⟨e⟩ => ⟨e, Finset.mem_univ e⟩
  obtain ⟨x0, _, hx0_min⟩ := Finset.exists_min_image Finset.univ cdist hne_univ
  set k := W.idxOf x0
  have hk : k < W.length := List.idxOf_lt_length_iff.mpr (hmem x0)
  let P := W.take k
  let Q := W.drop k
  have hPQ : W = P ++ Q := (List.take_append_drop k W).symm
  let W1 := Q ++ P
  have hW1_len : W1.length = W.length := by simp [W1, P, Q]; omega
  have hW1_nd : W1.Nodup := by
    have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
    exact (hperm.nodup_iff).mp hnd
  have hW1_mem : ∀ x, x ∈ W1 := fun x => by
    have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
    exact hperm.subset (hmem x)
  have hW1_zero : W1[0]'(by omega) = x0 := by
    have hQpos : 0 < Q.length := by simp [Q]; omega
    rw [List.getElem_append_left hQpos]
    simp [Q, k]
  have hW1_idx : ∀ y : ι × Bool, W1.idxOf y = (W.idxOf y + W.length - k) % W.length := by
    intro y
    have hy : W.idxOf y < W.length := List.idxOf_lt_length_iff.mpr (hmem y)
    have hpos_lt : (W.idxOf y + W.length - k) % W.length < W1.length := by rw [hW1_len]; exact Nat.mod_lt _ hpos
    have hget : W1[(W.idxOf y + W.length - k) % W.length]'hpos_lt = y := by
      by_cases hle : k ≤ W.idxOf y
      · have hmod : (W.idxOf y + W.length - k) % W.length = W.idxOf y - k := by
          have : W.idxOf y + W.length - k = (W.idxOf y - k) + W.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
        have hltQ : W.idxOf y - k < Q.length := by simp [Q]; omega
        rw [List.getElem_append_left hltQ]
        simp [Q, Nat.add_sub_cancel' hle]
      · have hmod : (W.idxOf y + W.length - k) % W.length = W.idxOf y + W.length - k :=
          Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have hgeQ : Q.length ≤ W.idxOf y + W.length - k := by simp [Q]; omega
        rw [List.getElem_append_right hgeQ]
        simp only [Q, List.length_drop, P, List.getElem_take]
        have : W.idxOf y + W.length - k - (W.length - k) = W.idxOf y := by omega
        simp [this]
    have h1 := List.Nodup.idxOf_getElem hW1_nd ((W.idxOf y + W.length - k) % W.length) hpos_lt
    rwa [hget] at h1
  set d := cdist x0
  have hd_ge2 : 2 ≤ d := hcdist_ge2 x0
  have hd_lt : d < W1.length := by rw [hW1_len]; exact Nat.mod_lt _ hpos
  have hW1_d : W1[d]'hd_lt = flipLit x0 := by
    have hidx : W1.idxOf (flipLit x0) = d := hW1_idx (flipLit x0)
    have hlt' : W1.idxOf (flipLit x0) < W1.length := by rw [hidx]; exact hd_lt
    have hg : W1[W1.idxOf (flipLit x0)]'hlt' = flipLit x0 := List.getElem_idxOf hlt'
    calc W1[d]'hd_lt = W1[W1.idxOf (flipLit x0)]'hlt' := by congr 1; exact hidx.symm
      _ = flipLit x0 := hg
  let y0 := W1[1]'(by omega)
  have hy0_ne_a : y0.1 ≠ x0.1 := by
    intro heq
    have : y0 = x0 ∨ y0 = flipLit x0 := by
      cases hy : y0.2 <;> cases hx : x0.2 <;> simp [flipLit, Prod.ext_iff, heq, hy, hx]
    rcases this with h1 | h2
    · have := (List.Nodup.getElem_inj_iff hW1_nd).mp (h1.trans hW1_zero.symm); omega
    · have := (List.Nodup.getElem_inj_iff hW1_nd).mp (h2.trans hW1_d.symm); omega
  have hfy0_gt_d : d < W1.idxOf (flipLit y0) := by
    have hy0_idx : W1.idxOf y0 = 1 := List.Nodup.idxOf_getElem hW1_nd 1 (by omega)
    have hfy0_lt : W1.idxOf (flipLit y0) < W1.length := List.idxOf_lt_length_iff.mpr (hW1_mem _)
    have hfy0_ne0 : W1.idxOf (flipLit y0) ≠ 0 := by
      intro h0
      have hg := List.getElem_idxOf hfy0_lt
      have heq : flipLit y0 = x0 := by rw [← hg, ← hW1_zero]; congr 1
      exact hy0_ne_a (by simpa [flipLit] using congrArg Prod.fst heq)
    have hfy0_ne1 : W1.idxOf (flipLit y0) ≠ 1 := by
      intro h1
      have hg := List.getElem_idxOf hfy0_lt
      have heq : flipLit y0 = y0 := by
        rw [← hg]; change W1[W1.idxOf (flipLit y0)]'hfy0_lt = W1[1]'(by omega); congr 1
      rcases y0 with ⟨yi, yb⟩; cases yb <;> simp [flipLit] at heq
    have hfy0_ned : W1.idxOf (flipLit y0) ≠ d := by
      intro hd'
      have hg := List.getElem_idxOf hfy0_lt
      have heq : flipLit y0 = flipLit x0 := by rw [← hg, ← hW1_d]; congr 1
      exact hy0_ne_a (by simpa [flipLit] using congrArg Prod.fst heq)
    by_contra hle
    have hlt_d : W1.idxOf (flipLit y0) < d := by omega
    have hcdist_y0 : cdist y0 = W1.idxOf (flipLit y0) - 1 := by
      have h1 := hW1_idx y0
      have h2 := hW1_idx (flipLit y0)
      rw [hy0_idx] at h1
      have hmod_eq : (W.idxOf (flipLit y0) + W.length - W.idxOf y0) % W.length =
          (W1.idxOf (flipLit y0) + W.length - 1) % W.length := by
        have hiy := List.idxOf_lt_length_iff.mpr (hmem y0)
        have hify := List.idxOf_lt_length_iff.mpr (hmem (flipLit y0))
        have hcongr1 : W.idxOf y0 + W.length - k ≡ 1 [MOD W.length] := by
          rw [Nat.ModEq, ← h1, Nat.mod_eq_of_lt (by omega)]
        have hcongr2 : W.idxOf (flipLit y0) + W.length - k ≡ W1.idxOf (flipLit y0) [MOD W.length] := by
          rw [Nat.ModEq, ← h2, Nat.mod_eq_of_lt (by omega)]
        change (W.idxOf (flipLit y0) + W.length - W.idxOf y0) ≡ (W1.idxOf (flipLit y0) + W.length - 1) [MOD W.length]
        have hadd1 : (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + (W.idxOf y0 + W.length - k) =
            (W.idxOf (flipLit y0) + W.length - k) + W.length := by omega
        have hadd2 : (W1.idxOf (flipLit y0) + W.length - 1) + 1 =
            W1.idxOf (flipLit y0) + W.length := by omega
        have hmodL : (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + 1 ≡
            W1.idxOf (flipLit y0) + W.length [MOD W.length] := by
          calc (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + 1
              ≡ (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + (W.idxOf y0 + W.length - k) [MOD W.length] :=
                Nat.ModEq.add_left _ hcongr1.symm
            _ = (W.idxOf (flipLit y0) + W.length - k) + W.length := hadd1
            _ ≡ W1.idxOf (flipLit y0) + W.length [MOD W.length] := Nat.ModEq.add_right _ hcongr2
        rw [← hadd2] at hmodL
        exact Nat.ModEq.add_right_cancel' 1 hmodL
      dsimp [cdist]
      rw [hmod_eq]
      have hsub : W1.idxOf (flipLit y0) + W.length - 1 = (W1.idxOf (flipLit y0) - 1) + W.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmin := hx0_min y0 (Finset.mem_univ y0)
    omega
  set e := W1.idxOf (flipLit y0)
  have he_lt : e < W1.length := List.idxOf_lt_length_iff.mpr (hW1_mem _)
  have hW1_e : W1[e]'he_lt = flipLit y0 := List.getElem_idxOf he_lt
  let U : List (ι × Bool) := []
  let V : List (ι × Bool) := (W1.drop 2).take (d - 2)
  let X : List (ι × Bool) := (W1.drop (d + 1)).take (e - (d + 1))
  let Y : List (ι × Bool) := W1.drop (e + 1)
  refine ⟨x0.1, y0.1, x0.2, y0.2, U, V, X, Y, P, Q, hy0_ne_a.symm, hPQ, ?_⟩
  have h1 : W1 = W1.take 1 ++ W1.drop 1 := (List.take_append_drop 1 W1).symm
  have htake1 : W1.take 1 = [(x0.1, x0.2)] := by
    have := list_take_one_drop W1 0 (by omega); simp [hW1_zero] at this; exact this
  have h2 : W1.drop 1 = (W1.drop 1).take 1 ++ W1.drop 2 := by
    conv_lhs => rw [← List.take_append_drop 1 (W1.drop 1), List.drop_drop]
  have htake2 : (W1.drop 1).take 1 = [(y0.1, y0.2)] := by
    have := list_take_one_drop W1 1 (by omega); simpa [y0] using this
  have h3 : W1.drop 2 = V ++ W1.drop d := by
    have := (List.take_append_drop (d - 2) (W1.drop 2)).symm
    rw [List.drop_drop, show 2 + (d - 2) = d by omega] at this
    exact this
  have h4 : W1.drop d = (W1.drop d).take 1 ++ W1.drop (d + 1) := by
    conv_lhs => rw [← List.take_append_drop 1 (W1.drop d), List.drop_drop]
  have htake_d : (W1.drop d).take 1 = [(x0.1, !x0.2)] := by
    have := list_take_one_drop W1 d hd_lt; rw [hW1_d] at this; exact this
  have h5 : W1.drop (d + 1) = X ++ W1.drop e := by
    have := (List.take_append_drop (e - (d + 1)) (W1.drop (d + 1))).symm
    rw [List.drop_drop, show (d + 1) + (e - (d + 1)) = e by omega] at this
    exact this
  have h6 : W1.drop e = (W1.drop e).take 1 ++ Y := by
    conv_lhs => rw [← List.take_append_drop 1 (W1.drop e), List.drop_drop]
  have htake_e : (W1.drop e).take 1 = [(y0.1, !y0.2)] := by
    have := list_take_one_drop W1 e he_lt; rw [hW1_e] at this; exact this
  change W1 = _
  rw [h1, htake1, h2, htake2, h3, h4, htake_d, h5, h6, htake_e]
  simp [U, List.append_assoc]

def handleAutom {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (u v x : FreeGroup ι)
    (hu : ∀ φ : FreeGroup ι →* FreeGroup ι, (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) → φ u = u)
    (hv : ∀ φ : FreeGroup ι →* FreeGroup ι, (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) → φ v = v)
    (hx : ∀ φ : FreeGroup ι →* FreeGroup ι, (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) → φ x = x) :
    FreeGroup ι ≃* FreeGroup ι := by
  let fwd : FreeGroup ι →* FreeGroup ι := FreeGroup.lift fun c =>
    if c = a then (x * v * u) * FreeGroup.of a * u⁻¹
    else if c = b then FreeGroup.of b * (v * u)⁻¹
    else FreeGroup.of c
  let bwd : FreeGroup ι →* FreeGroup ι := FreeGroup.lift fun c =>
    if c = a then (x * v * u)⁻¹ * FreeGroup.of a * u
    else if c = b then FreeGroup.of b * (v * u)
    else FreeGroup.of c
  have hfwd_fix : ∀ c, c ≠ a → c ≠ b → fwd (FreeGroup.of c) = FreeGroup.of c := by
    intro c hca hcb; simp [fwd, hca, hcb]
  have hbwd_fix : ∀ c, c ≠ a → c ≠ b → bwd (FreeGroup.of c) = FreeGroup.of c := by
    intro c hca hcb; simp [bwd, hca, hcb]
  have h1 : bwd.comp fwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro c
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have hfc : fwd (FreeGroup.of c) =
        if c = a then (x * v * u) * FreeGroup.of a * u⁻¹
        else if c = b then FreeGroup.of b * (v * u)⁻¹
        else FreeGroup.of c := by simp [fwd]
    rw [hfc]
    by_cases hca : c = a
    · subst hca
      simp only [ite_true, map_mul, map_inv, hu bwd hbwd_fix, hv bwd hbwd_fix, hx bwd hbwd_fix]
      have hba : bwd (FreeGroup.of c) = (x * v * u)⁻¹ * FreeGroup.of c * u := by simp [bwd]
      rw [hba]; group
    · by_cases hcb : c = b
      · subst hcb
        simp only [if_neg hca, ite_true, map_mul, map_inv, hu bwd hbwd_fix, hv bwd hbwd_fix]
        have hbb : bwd (FreeGroup.of c) = FreeGroup.of c * (v * u) := by simp [bwd, hca]
        rw [hbb]; group
      · simp [hca, hcb, bwd]
  have h2 : fwd.comp bwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro c
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have hbc : bwd (FreeGroup.of c) =
        if c = a then (x * v * u)⁻¹ * FreeGroup.of a * u
        else if c = b then FreeGroup.of b * (v * u)
        else FreeGroup.of c := by simp [bwd]
    rw [hbc]
    by_cases hca : c = a
    · subst hca
      simp only [ite_true, map_mul, map_inv, hu fwd hfwd_fix, hv fwd hfwd_fix, hx fwd hfwd_fix]
      have hfa : fwd (FreeGroup.of c) = (x * v * u) * FreeGroup.of c * u⁻¹ := by simp [fwd]
      rw [hfa]; group
    · by_cases hcb : c = b
      · subst hcb
        simp only [if_neg hca, ite_true, map_mul, map_inv, hu fwd hfwd_fix, hv fwd hfwd_fix]
        have hfb : fwd (FreeGroup.of c) = FreeGroup.of c * (v * u)⁻¹ := by simp [fwd, hca]
        rw [hfb]; group
      · simp [hca, hcb, fwd]
  exact
  { toFun := fwd, invFun := bwd,
    left_inv := fun w => DFunLike.congr_fun h1 w,
    right_inv := fun w => DFunLike.congr_fun h2 w,
    map_mul' := fun w1 w2 => fwd.map_mul w1 w2 }

lemma listNext_succ_of_append {β : Type*} [DecidableEq β]
    (W P Q : List β) (u v : β) (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hW : W = P ++ [u, v] ++ Q) : listNext W hnd hmem u = v := by
  subst hW
  have hi : P.length < (P ++ [u, v] ++ Q).length := by simp
  have hi1 : P.length + 1 < (P ++ [u, v] ++ Q).length := by simp
  have hgetu : (P ++ [u, v] ++ Q)[P.length]'hi = u := by
    simp [List.append_assoc]
  have hgetv : (P ++ [u, v] ++ Q)[P.length + 1]'hi1 = v := by
    simp [List.append_assoc]
  have hstep := listNext_getElem (P ++ [u, v] ++ Q) hnd hmem P.length hi
  rw [hgetu] at hstep
  have hmod : (P.length + 1) % (P ++ [u, v] ++ Q).length = P.length + 1 := Nat.mod_eq_of_lt hi1
  simp only [hmod, hgetv] at hstep
  exact hstep

lemma listNext_last_of_cons {β : Type*} [DecidableEq β]
    (W M : List β) (v u : β) (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hW : W = [v] ++ M ++ [u]) : listNext W hnd hmem u = v := by
  subst hW
  have hi : 1 + M.length < ([v] ++ M ++ [u]).length := by simp; omega
  have hgetu : ([v] ++ M ++ [u])[1 + M.length]'hi = u := by
    rw [List.getElem_append_right (by simp)]; simp
  have hstep := listNext_getElem ([v] ++ M ++ [u]) hnd hmem (1 + M.length) hi
  rw [hgetu] at hstep
  have hmod : (1 + M.length + 1) % ([v] ++ M ++ [u]).length = 0 := by
    have : 1 + M.length + 1 = ([v] ++ M ++ [u]).length := by simp; omega
    rw [this, Nat.mod_self]
  simp only [hmod] at hstep
  simpa using hstep

lemma isSingleCycle_of_firstReturn_sub {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (P : α → Prop) (c' : Equiv.Perm { z : α // P z })
    (hstep : ∀ z : { z : α // P z }, ∃ k : ℕ, 1 ≤ k ∧ (c' z).1 = c^[k] z.1 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] z.1)) :
    IsSingleCycle c' := by
  have hind : ∀ (n : ℕ) (a b : { z : α // P z }), c^[n] a.1 = b.1 →
      ∃ m : ℕ, c'^[m] a = b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hnab
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, Subtype.ext hnab⟩
      · obtain ⟨k, hk1, hca, hskip⟩ := hstep a
        have hkn : k ≤ n := by
          by_contra hlt
          exact hskip n (by omega) (by omega) (hnab ▸ b.2)
        have hrem : c^[n - k] (c' a).1 = b.1 := by
          rw [hca, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnab]
        obtain ⟨m, hm⟩ := ih (n - k) (by omega) (c' a) b hrem
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro a b
  obtain ⟨n, hn⟩ := hsingle a.1 b.1
  exact hind n a b hn

def listHeadD {α : Type*} (L : List α) (d : α) : α :=
  match L with
  | v :: _ => v
  | [] => d

lemma follow_four_markers {α : Type*} (c : Equiv.Perm α) (P : α → Prop)
    (A B C D : List α) (ma mb mc md : α)
    (hna : ¬ P ma) (hnb : ¬ P mb) (hnc : ¬ P mc) (hnd_m : ¬ P md)
    (hca : c ma = listHeadD A mb)
    (hcb : c mb = listHeadD B mc)
    (hcc : c mc = listHeadD C md)
    (hcd : c md = listHeadD D ma)
    (v : α) (rest : List α) (hABCD : A ++ B ++ C ++ D = v :: rest) :
    ∃ k : ℕ, 1 ≤ k ∧ c^[k] ma = v ∧ ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] ma) := by
  cases A with
  | cons a1 A' =>
    simp only [List.cons_append, List.cons.injEq] at hABCD
    exact ⟨1, le_rfl, by simp [listHeadD, hca, hABCD.1], fun j hj1 hj2 => by omega⟩
  | nil =>
    cases B with
    | cons b1 B' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hABCD
      refine ⟨2, by omega, ?_, fun j hj1 hj2 => ?_⟩
      · change c (c ma) = v; simp [listHeadD] at hca hcb; rw [hca, hcb]; exact hABCD.1
      · have hj1' : j = 1 := by omega
        subst hj1'; simp [listHeadD, Function.iterate_one, hca, hnb]
    | nil =>
      cases C with
      | cons c1 C' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hABCD
        refine ⟨3, by omega, by simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hcc, hABCD.1], fun j hj1 hj2 => ?_⟩
        have : j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl
        · simp [listHeadD, hca, hnb]
        · simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hnc]
      | nil =>
        cases D with
        | cons d1 D' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hABCD
          refine ⟨4, by omega, by simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hcc, hcd, hABCD.1], fun j hj1 hj2 => ?_⟩
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl
          · simp [listHeadD, hca, hnb]
          · simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hnc]
          · simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hcc, hnd_m]
        | nil => simp at hABCD

/-- Generic cyclic-next in `L = Pre ++ [u] ++ Post`: equals `head(Post ++ Pre ++ [u])`! -/
lemma listNext_emb_eq_head {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (W' : List β) (hnd' : W'.Nodup) (hmem' : ∀ z, z ∈ W')
    (emb : β → γ) (hemb : Function.Injective emb)
    (Pre Post : List γ) (u v : β) (rest : List γ)
    (hmap : W'.map emb = Pre ++ [emb u] ++ Post)
    (hhead : Post ++ Pre ++ [emb u] = emb v :: rest) :
    listNext W' hnd' hmem' u = v := by
  have hlen : W'.length = (Pre ++ [emb u] ++ Post).length := by
    rw [← hmap, List.length_map]
  have hi : Pre.length < W'.length := by rw [hlen]; simp
  have hgu : W'[Pre.length]'hi = u := by
    apply hemb
    have h1 : (Pre ++ [emb u] ++ Post)[Pre.length]'(by simp) = emb u := by simp
    calc emb (W'[Pre.length]'hi)
        = (W'.map emb)[Pre.length]'(by rw [List.length_map]; exact hi) := (List.getElem_map _).symm
      _ = (Pre ++ [emb u] ++ Post)[Pre.length]'(by simp) := by simp [hmap]
      _ = emb u := h1
  have hstep := listNext_getElem W' hnd' hmem' Pre.length hi
  rw [hgu] at hstep
  rw [hstep]
  apply hemb
  have hnext_lt : (Pre.length + 1) % W'.length < W'.length := Nat.mod_lt _ (by omega)
  have hgm : emb (W'[(Pre.length + 1) % W'.length]'hnext_lt) =
      (W'.map emb)[(Pre.length + 1) % W'.length]'(by rw [List.length_map]; exact hnext_lt) :=
    (List.getElem_map _).symm
  rw [hgm]
  cases Post with
  | cons p0 Post' =>
    have hp0 : p0 = emb v := by simp at hhead; exact hhead.1
    have hmod : (Pre.length + 1) % W'.length = Pre.length + 1 := Nat.mod_eq_of_lt (by rw [hlen]; simp)
    have h1 : (Pre ++ [emb u] ++ (p0 :: Post'))[Pre.length + 1]'(by simp) = emb v := by
      simp [List.append_assoc, hp0]
    calc (W'.map emb)[(Pre.length + 1) % W'.length]'(by rw [List.length_map]; exact hnext_lt)
        = (Pre ++ [emb u] ++ (p0 :: Post'))[Pre.length + 1]'(by simp) := by simp [hmap, hmod]
      _ = emb v := h1
  | nil =>
    have hmod : (Pre.length + 1) % W'.length = 0 := by
      have : Pre.length + 1 = W'.length := by rw [hlen]; simp
      rw [this, Nat.mod_self]
    have h0_lt : 0 < W'.length := by omega
    have hmod_get : (W'.map emb)[(Pre.length + 1) % W'.length]'(by rw [List.length_map]; exact hnext_lt) =
        (W'.map emb)[0]'(by rw [List.length_map]; exact h0_lt) := by simp only [hmod]
    rw [hmod_get]
    cases Pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hhead
      have h1 : ([] ++ [emb u] ++ [])[0]'(by simp) = emb v := by simp [hhead.1]
      calc (W'.map emb)[0]'(by rw [List.length_map]; exact h0_lt)
          = ([] ++ [emb u] ++ [])[0]'(by simp) := by simp [hmap]
        _ = emb v := h1
    | cons a0 Pre' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hhead
      have h1 : ((a0 :: Pre') ++ [emb u] ++ [])[0]'(by simp) = emb v := by simp [hhead.1]
      calc (W'.map emb)[0]'(by rw [List.length_map]; exact h0_lt)
          = ((a0 :: Pre') ++ [emb u] ++ [])[0]'(by simp) := by simp [hmap]
        _ = emb v := h1

/-- Opaque helper so Lean never unfolds `List.pmap` inside `wordCorner_cut_isSingleCycle`. -/
lemma wordCorner_cut_isSingleCycle_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (sa sb : Bool)
    (U V X Y W1 : List (ι × Bool))
    (hW1 : W1 = [(a, sa)] ++ U ++ [(b, sb)] ++ V ++ [(a, !sa)] ++ X ++ [(b, !sb)] ++ Y)
    (hnd1 : W1.Nodup) (hmem1 : ∀ x, x ∈ W1)
    (hsingle1 : IsSingleCycle (wordCorner W1 hnd1 hmem1))
    (W' : List ({ i : ι // i ≠ a ∧ i ≠ b } × Bool))
    (hnd' : W'.Nodup) (hmem' : ∀ z, z ∈ W')
    (hW'_map : W'.map (fun z => (z.1.1, z.2)) = Y ++ X ++ V ++ U) :
    IsSingleCycle (wordCorner W' hnd' hmem') := by
  let ι' := { i : ι // i ≠ a ∧ i ≠ b }
  let emb : ι' × Bool → ι × Bool := fun z => (z.1.1, z.2)
  let m0 : ι × Bool := (a, sa)
  let m1 : ι × Bool := (b, sb)
  let m2 : ι × Bool := (a, !sa)
  let m3 : ι × Bool := (b, !sb)
  let L := Y ++ X ++ V ++ U
  have hW'_mapL : W'.map emb = L := hW'_map
  have hP_all : ∀ z ∈ L, z.1 ≠ a ∧ z.1 ≠ b := by
    intro z hz
    have hz' : z ∈ W'.map emb := hW'_mapL.symm ▸ hz
    rcases List.mem_map.mp hz' with ⟨z', _, rfl⟩
    exact z'.1.2
  have hemb_inj : Function.Injective emb := by
    intro z1 z2 h; rcases z1 with ⟨⟨i1, h1⟩, b1⟩; rcases z2 with ⟨⟨i2, h2⟩, b2⟩
    simp [emb] at h; rcases h with ⟨rfl, rfl⟩; rfl
  let P : ι × Bool → Prop := fun w => w.1 ≠ a ∧ w.1 ≠ b
  let eSub : (ι' × Bool) ≃ { w : ι × Bool // P w } :=
    { toFun := fun z => ⟨emb z, z.1.2⟩
      invFun := fun w => (⟨w.1.1, w.2⟩, w.1.2)
      left_inv := fun ⟨⟨i, hi⟩, s⟩ => rfl
      right_inv := fun ⟨⟨i, s⟩, hw⟩ => rfl }
  set c := wordCorner W1 hnd1 hmem1
  set c' := wordCorner W' hnd' hmem'
  have hm_notP : ¬ P m0 ∧ ¬ P m1 ∧ ¬ P m2 ∧ ¬ P m3 := by simp [P, m0, m1, m2, m3]
  have hc_m0 : c m0 = listHeadD X m3 := by
    change listNext W1 hnd1 hmem1 (flipLit m0) = _
    have hfl : flipLit m0 = m2 := rfl; rw [hfl]
    cases X with
    | nil => exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V) Y m2 m3 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v X' => exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V) (X' ++ [m3] ++ Y) m2 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hc_m3 : c m3 = listHeadD V m2 := by
    change listNext W1 hnd1 hmem1 (flipLit m3) = _
    have hfl : flipLit m3 = m1 := by simp [flipLit, m1, m3]
    rw [hfl]
    cases V with
    | nil => exact listNext_succ_of_append W1 ([m0] ++ U) (X ++ [m3] ++ Y) m1 m2 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v V' => exact listNext_succ_of_append W1 ([m0] ++ U) (V' ++ [m2] ++ X ++ [m3] ++ Y) m1 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hc_m2 : c m2 = listHeadD U m1 := by
    change listNext W1 hnd1 hmem1 (flipLit m2) = _
    have hfl : flipLit m2 = m0 := by simp [flipLit, m0, m2]
    rw [hfl]
    cases U with
    | nil => exact listNext_succ_of_append W1 [] (V ++ [m2] ++ X ++ [m3] ++ Y) m0 m1 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v U' => exact listNext_succ_of_append W1 [] (U' ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ Y) m0 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hc_m1 : c m1 = listHeadD Y m0 := by
    change listNext W1 hnd1 hmem1 (flipLit m1) = _
    have hfl : flipLit m1 = m3 := rfl; rw [hfl]
    cases Y with
    | nil => exact listNext_last_of_cons W1 (U ++ [m1] ++ V ++ [m2] ++ X) m0 m3 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v Y' => exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ X) Y' m3 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hsingle_sub : IsSingleCycle (eSub.symm.trans (c'.trans eSub)) := by
    apply isSingleCycle_of_firstReturn_sub c hsingle1 P (eSub.symm.trans (c'.trans eSub))
    intro w
    let z : ι' × Bool := eSub.symm w
    let u : ι' × Bool := flipLit z
    have hfl_w : flipLit w.1 = emb u := rfl
    have huL : emb u ∈ L := hW'_mapL ▸ List.mem_map_of_mem (hmem' u)
    have hmarker_ret : ∀ (Pre Post A B C D : List (ι × Bool)) (ma mb mc md : ι × Bool),
        L = Pre ++ [emb u] ++ Post →
        Post ++ Pre ++ [emb u] = A ++ B ++ C ++ D →
        ¬ P ma → ¬ P mb → ¬ P mc → ¬ P md →
        c w.1 = ma →
        c ma = listHeadD A mb →
        c mb = listHeadD B mc →
        c mc = listHeadD C md →
        c md = listHeadD D ma →
        ∃ k : ℕ, 1 ≤ k ∧ ((eSub.symm.trans (c'.trans eSub)) w).1 = c^[k] w.1 ∧
          ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] w.1) := by
      intro Pre Post A B C D ma mb mc md hLsplit hcyc hna hnb hnc hnd_m hcw hca hcb hcc hcd
      have hne : A ++ B ++ C ++ D ≠ [] := by rw [← hcyc]; simp
      obtain ⟨v, rest, hseq⟩ := List.exists_cons_of_ne_nil hne
      have hvL : v ∈ L := by
        have hv_mem : v ∈ Post ++ Pre ++ [emb u] := by rw [hcyc, hseq]; exact List.mem_cons_self
        rw [hLsplit]
        simp only [List.mem_append] at hv_mem ⊢
        rcases hv_mem with (h | h) | h
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
      let v' : ι' × Bool := eSub.symm ⟨v, hP_all v hvL⟩
      have hv_emb : emb v' = v := rfl
      have hv_eq : listNext W' hnd' hmem' u = v' :=
        listNext_emb_eq_head W' hnd' hmem' emb hemb_inj Pre Post u v' rest
          (hW'_mapL.trans hLsplit) (by rw [hcyc, hseq, hv_emb])
      obtain ⟨k, hk1, hcm, hskip⟩ := follow_four_markers c P A B C D ma mb mc md
        hna hnb hnc hnd_m hca hcb hcc hcd v rest hseq
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · have hstep : ((eSub.symm.trans (c'.trans eSub)) w).1 = emb (listNext W' hnd' hmem' u) := rfl
        rw [hstep, hv_eq, hv_emb, Function.iterate_succ_apply, hcw, hcm]
      · intro j hj1 hj2
        cases j with
        | zero => omega
        | succ j' =>
          rw [Function.iterate_succ_apply, hcw]
          by_cases hj'0 : j' = 0
          · subst hj'0; simpa using hna
          · exact hskip j' (by omega) (by omega)
    have hsingle_ret : ∀ (Pre Post : List (ι × Bool)) (v : ι × Bool) (hvL : v ∈ L),
        c w.1 = v → L = Pre ++ [emb u, v] ++ Post →
        ∃ k : ℕ, 1 ≤ k ∧ ((eSub.symm.trans (c'.trans eSub)) w).1 = c^[k] w.1 ∧
          ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] w.1) := by
      intro Pre Post v hvL hcw hLsplit
      let v' : ι' × Bool := eSub.symm ⟨v, hP_all v hvL⟩
      have hv_eq : listNext W' hnd' hmem' u = v' :=
        listNext_emb_eq_head W' hnd' hmem' emb hemb_inj Pre (v :: Post) u v' (Post ++ Pre ++ [emb u])
          (by rw [hW'_mapL, hLsplit]; simp [List.append_assoc]) (by simp [v', emb, eSub, List.append_assoc])
      exact ⟨1, le_rfl, by show emb (listNext W' hnd' hmem' u) = c w.1; rw [hv_eq]; exact hcw.symm,
        fun j hj1 hj2 => by omega⟩
    simp only [L, List.mem_append] at huL
    rcases huL with ((huY | huX) | huV) | huU
    · obtain ⟨y1, y2, hY⟩ := List.append_of_mem huY
      cases y2 with
      | cons v y2' =>
        exact hsingle_ret y1 (y2' ++ X ++ V ++ U) v (by simp [L, hY])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ y1) y2'
                (emb u) v hnd1 hmem1 (by rw [hW1, hY]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hY, List.append_assoc])
      | nil =>
        exact hmarker_ret y1 (X ++ V ++ U) X V U Y m0 m3 m2 m1
          (by simp [L, hY, List.append_assoc]) (by simp [hY, List.append_assoc])
          hm_notP.1 hm_notP.2.2.2 hm_notP.2.2.1 hm_notP.2.1
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m0; rw [hfl_w]
              exact listNext_last_of_cons W1 (U ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ y1) m0 (emb u) hnd1 hmem1
                (by rw [hW1, hY]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m0 hc_m3 hc_m2 hc_m1
    · obtain ⟨x1, x2, hX⟩ := List.append_of_mem huX
      cases x2 with
      | cons v x2' =>
        exact hsingle_ret (Y ++ x1) (x2' ++ V ++ U) v (by simp [L, hX])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ x1) (x2' ++ [m3] ++ Y)
                (emb u) v hnd1 hmem1 (by rw [hW1, hX]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hX, List.append_assoc])
      | nil =>
        exact hmarker_ret (Y ++ x1) (V ++ U) V U Y X m3 m2 m1 m0
          (by simp [L, hX, List.append_assoc]) (by simp [hX, List.append_assoc])
          hm_notP.2.2.2 hm_notP.2.2.1 hm_notP.2.1 hm_notP.1
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m3; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ x1) Y (emb u) m3 hnd1 hmem1
                (by rw [hW1, hX]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m3 hc_m2 hc_m1 hc_m0
    · obtain ⟨v1, v2, hV⟩ := List.append_of_mem huV
      cases v2 with
      | cons v v2' =>
        exact hsingle_ret (Y ++ X ++ v1) (v2' ++ U) v (by simp [L, hV])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ v1) (v2' ++ [m2] ++ X ++ [m3] ++ Y)
                (emb u) v hnd1 hmem1 (by rw [hW1, hV]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hV, List.append_assoc])
      | nil =>
        exact hmarker_ret (Y ++ X ++ v1) U U Y X V m2 m1 m0 m3
          (by simp [L, hV, List.append_assoc]) (by simp [hV, List.append_assoc])
          hm_notP.2.2.1 hm_notP.2.1 hm_notP.1 hm_notP.2.2.2
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m2; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ v1) (X ++ [m3] ++ Y) (emb u) m2 hnd1 hmem1
                (by rw [hW1, hV]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m2 hc_m1 hc_m0 hc_m3
    · obtain ⟨u1, u2, hU⟩ := List.append_of_mem huU
      cases u2 with
      | cons v u2' =>
        exact hsingle_ret (Y ++ X ++ V ++ u1) u2' v (by simp [L, hU])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ u1) (u2' ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ Y)
                (emb u) v hnd1 hmem1 (by rw [hW1, hU]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hU, List.append_assoc])
      | nil =>
        exact hmarker_ret (Y ++ X ++ V ++ u1) [] Y X V U m1 m0 m3 m2
          (by simp [L, hU, List.append_assoc]) (by simp [hU, List.append_assoc])
          hm_notP.2.1 hm_notP.1 hm_notP.2.2.2 hm_notP.2.2.1
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m1; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ u1) (V ++ [m2] ++ X ++ [m3] ++ Y) (emb u) m1 hnd1 hmem1
                (by rw [hW1, hU]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m1 hc_m0 hc_m3 hc_m2
  intro z1 z2
  obtain ⟨n, hn⟩ := hsingle_sub (eSub z1) (eSub z2)
  refine ⟨n, ?_⟩
  have hconj : ∀ m z, (eSub.symm.trans (c'.trans eSub))^[m] (eSub z) = eSub (c'^[m] z) := by
    intro m; induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
  rw [hconj] at hn
  exact eSub.injective hn

lemma wordCorner_cut_isSingleCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (sa sb : Bool)
    (U V X Y : List (ι × Bool))
    (W1 : List (ι × Bool))
    (hW1 : W1 = [(a, sa)] ++ U ++ [(b, sb)] ++ V ++ [(a, !sa)] ++ X ++ [(b, !sb)] ++ Y)
    (hnd1 : W1.Nodup) (hmem1 : ∀ x, x ∈ W1)
    (hsingle1 : IsSingleCycle (wordCorner W1 hnd1 hmem1)) :
    let ι' := { i : ι // i ≠ a ∧ i ≠ b }
    let emb : ι' × Bool → ι × Bool := fun z => (z.1.1, z.2)
    ∃ (W' : List (ι' × Bool)) (hnd' : W'.Nodup) (hmem' : ∀ z, z ∈ W'),
      W'.map emb = Y ++ X ++ V ++ U ∧
      IsSingleCycle (wordCorner W' hnd' hmem') := by
  intro ι' emb
  let m0 : ι × Bool := (a, sa)
  let m1 : ι × Bool := (b, sb)
  let m2 : ι × Bool := (a, !sa)
  let m3 : ι × Bool := (b, !sb)
  have hperm_main : W1.Perm ([m0, m1, m2, m3] ++ (Y ++ X ++ V ++ U)) := by
    have h1 : W1 = m0 :: (U ++ m1 :: (V ++ m2 :: (X ++ m3 :: Y))) := by
      rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc]
    rw [h1]
    apply List.Perm.cons
    refine List.Perm.trans List.perm_middle ?_
    apply List.Perm.cons
    have h2 : U ++ (V ++ m2 :: (X ++ m3 :: Y)) = (U ++ V) ++ m2 :: (X ++ m3 :: Y) := by
      simp [List.append_assoc]
    rw [h2]
    refine List.Perm.trans List.perm_middle ?_
    apply List.Perm.cons
    have h3 : (U ++ V) ++ (X ++ m3 :: Y) = ((U ++ V) ++ X) ++ m3 :: Y := by
      simp [List.append_assoc]
    rw [h3]
    refine List.Perm.trans List.perm_middle ?_
    apply List.Perm.cons
    have hUVXY : (((U ++ V) ++ X) ++ Y).Perm (Y ++ (X ++ (V ++ U))) := by
      refine List.Perm.trans List.perm_append_comm ?_
      apply List.Perm.append_left
      refine List.Perm.trans List.perm_append_comm ?_
      apply List.Perm.append_left
      exact List.perm_append_comm
    simpa [List.append_assoc] using hUVXY
  have hP_all : ∀ z ∈ Y ++ X ++ V ++ U, z.1 ≠ a ∧ z.1 ≠ b := by
    intro z hz
    have hnd_perm : ([m0, m1, m2, m3] ++ (Y ++ X ++ V ++ U)).Nodup := (hperm_main.nodup_iff).mp hnd1
    have hdisj := (List.nodup_append.mp hnd_perm).2.2
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · rcases z with ⟨zi, zb⟩; dsimp at ha; subst ha
      have : (zi, zb) = m0 ∨ (zi, zb) = m2 := by cases zb <;> cases sa <;> simp [m0, m2]
      rcases this with h | h
      · exact hdisj m0 (by simp) (zi, zb) hz h.symm
      · exact hdisj m2 (by simp) (zi, zb) hz h.symm
    · rcases z with ⟨zi, zb⟩; dsimp at hb; subst hb
      have : (zi, zb) = m1 ∨ (zi, zb) = m3 := by cases zb <;> cases sb <;> simp [m1, m3]
      rcases this with h | h
      · exact hdisj m1 (by simp) (zi, zb) hz h.symm
      · exact hdisj m3 (by simp) (zi, zb) hz h.symm
  let L := Y ++ X ++ V ++ U
  let W' : List (ι' × Bool) := L.pmap (fun z hz => (⟨z.1, hP_all z hz⟩, z.2)) (fun _ h => h)
  have hW'_map : W'.map emb = L := by
    dsimp [W', emb]; rw [List.map_pmap]
    simpa using List.pmap_eq_map (p := fun z => z ∈ L) (f := fun z _ => z) (fun _ h => h)
  have hemb_inj : Function.Injective emb := by
    intro z1 z2 h; rcases z1 with ⟨⟨i1, h1⟩, b1⟩; rcases z2 with ⟨⟨i2, h2⟩, b2⟩
    simp [emb] at h; rcases h with ⟨rfl, rfl⟩; rfl
  have hL_nd : L.Nodup := (List.nodup_append.mp ((hperm_main.nodup_iff).mp hnd1)).2.1
  have hnd' : W'.Nodup := List.Nodup.of_map emb (hW'_map ▸ hL_nd)
  have hmem' : ∀ z : ι' × Bool, z ∈ W' := by
    intro z
    have hzW1 : emb z ∈ W1 := hmem1 (emb z)
    have hzL : emb z ∈ L := by
      rw [hW1] at hzW1
      simp only [L, List.mem_append, List.mem_singleton] at hzW1 ⊢
      rcases hzW1 with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact absurd (congrArg Prod.fst h) z.1.2.1
      · right; exact h
      · exact absurd (congrArg Prod.fst h) z.1.2.2
      · left; right; exact h
      · exact absurd (congrArg Prod.fst h) z.1.2.1
      · left; left; right; exact h
      · exact absurd (congrArg Prod.fst h) z.1.2.2
      · left; left; left; exact h
    rw [← hW'_map] at hzL
    rcases List.mem_map.mp hzL with ⟨z', hz', heq⟩
    exact hemb_inj heq ▸ hz'
  exact ⟨W', hnd', hmem', hW'_map,
    wordCorner_cut_isSingleCycle_aux a b sa sb U V X Y W1 hW1 hnd1 hmem1 hsingle1 W' hnd' hmem' hW'_map⟩

/-- Brahana Word Normalization: every single-cycle orientable word on `n` generators
has `Even n` and is carried by a `MulEquiv` to a conjugate of `surfaceRelator (n / 2)`. -/
theorem brahana_normalize : ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = n) (W : List (ι × Bool))
    (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hsingle : IsSingleCycle (wordCorner W hnd hmem)),
    Even n ∧ ∃ (Φ : FreeGroup ι ≃* FreeGroup (Fin (n / 2) × Bool))
      (t : FreeGroup (Fin (n / 2) × Bool)),
      Φ (evalWord W) = t * surfaceRelator (n / 2) * t⁻¹ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ι _ _ hcard W hnd hmem hsingle
    by_cases hn0 : n = 0
    · subst hn0
      haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      haveI : IsEmpty (Fin 0 × Bool) := ⟨fun x => Fin.elim0 x.1⟩
      have hW0 : W = [] := by
        cases W with
        | nil => rfl
        | cons x _ => exact IsEmpty.elim inferInstance x.1
      refine ⟨⟨0, rfl⟩, FreeGroup.freeGroupCongr (Equiv.equivOfIsEmpty _ _), 1, ?_⟩
      simp [hW0, evalWord, surfaceRelator]
    by_cases hn1 : n = 1
    · subst hn1
      exfalso
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      have hlen : W.length = 2 := by
        have h1 : W.toFinset.card = W.length := List.toFinset_card_of_nodup hnd
        have h2 : W.toFinset = Finset.univ := by ext x; simp [hmem x]
        rw [← h1, h2, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, hcard]
      have hfix : ∀ x : ι × Bool, wordCorner W hnd hmem x = x := by
        intro x
        have hlt : W.idxOf (flipLit x) < W.length := List.idxOf_lt_length_iff.mpr (hmem _)
        have hlt2 : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem _)
        have hne : W.idxOf (flipLit x) ≠ W.idxOf x := by
          intro h
          have h1 : flipLit x = x := by
            have g1 : W[W.idxOf (flipLit x)]'hlt = flipLit x := List.getElem_idxOf hlt
            have g2 : W[W.idxOf x]'hlt2 = x := List.getElem_idxOf hlt2
            calc flipLit x = W[W.idxOf (flipLit x)]'hlt := g1.symm
              _ = W[W.idxOf x]'hlt2 := by congr 1
              _ = x := g2
          rcases x with ⟨_, b⟩; cases b <;> simp [flipLit] at h1
        have hnext_eq : (W.idxOf (flipLit x) + 1) % W.length = W.idxOf x := by
          have h1 : W.idxOf (flipLit x) < 2 := by omega
          have h2 : W.idxOf x < 2 := by omega
          rw [hlen]; omega
        change listNext W hnd hmem (flipLit x) = x
        have hgf : W[W.idxOf (flipLit x)]'hlt = flipLit x := List.getElem_idxOf hlt
        conv_lhs => rw [← hgf]
        rw [listNext_getElem W hnd hmem (W.idxOf (flipLit x)) hlt]
        simp only [hnext_eq, List.getElem_idxOf]
      obtain ⟨m, hm⟩ := hsingle (i, false) (i, true)
      have hiter_id : ∀ k, (wordCorner W hnd hmem)^[k] (i, false) = (i, false) := fun k =>
        Function.IsFixedPt.iterate (hfix (i, false)) k
      rw [hiter_id m] at hm
      simp at hm
    have hn2 : 2 ≤ n := by omega
    have hcard2 : 2 ≤ Fintype.card ι := by omega
    have hnopin : ∀ x : ι × Bool, listNext W hnd hmem x ≠ flipLit x := by
      intro x hbad
      have hfix : wordCorner W hnd hmem (flipLit x) = flipLit x := by
        change listNext W hnd hmem (flipLit (flipLit x)) = flipLit x
        have hfl : flipLit (flipLit x) = x := flipLit.left_inv x
        rw [hfl, hbad]
      have hother : ∃ y : ι × Bool, y ≠ flipLit x := ⟨x, fun h => by
        rcases x with ⟨_, b⟩; cases b <;> simp [flipLit] at h⟩
      obtain ⟨y, hy⟩ := hother
      obtain ⟨m, hm⟩ := hsingle (flipLit x) y
      have : (wordCorner W hnd hmem)^[m] (flipLit x) = flipLit x :=
        Function.IsFixedPt.iterate hfix m
      exact hy (hm.symm.trans this)
    obtain ⟨a, b, sa, sb, U, V, X, Y, P, Q, hab, hPQ, hQP⟩ :=
      exists_linked_split hcard2 W hnd hmem hnopin
    let W1 := Q ++ P
    have hnd1 : W1.Nodup := by
      have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
      exact (hperm.nodup_iff).mp hnd
    have hmem1 : ∀ x, x ∈ W1 := fun x => by
      have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
      exact hperm.subset (hmem x)
    have hsingle1 : IsSingleCycle (wordCorner W1 hnd1 hmem1) := by
      have heq : wordCorner W1 hnd1 hmem1 = wordCorner W hnd hmem := by
        unfold wordCorner; congr 1
        subst hPQ
        exact listNext_rotate P Q hnd hmem hnd1 hmem1
      rw [heq]; exact hsingle
    obtain ⟨W', hnd', hmem', hW'_map, hsingle'⟩ :=
      wordCorner_cut_isSingleCycle a b hab sa sb U V X Y W1 hQP hnd1 hmem1 hsingle1
    let ι' := { i : ι // i ≠ a ∧ i ≠ b }
    have hcard' : Fintype.card ι' = n - 2 := by
      have h1 : Fintype.card ι' = (Finset.univ.filter fun i : ι => i ≠ a ∧ i ≠ b).card :=
        Fintype.card_subtype _
      have h2 : Finset.univ.filter (fun i : ι => i ≠ a ∧ i ≠ b) = (Finset.univ : Finset ι) \ {a, b} := by
        ext i; simp [not_or]
      have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset ι))
      rw [Finset.card_pair hab] at h3
      rw [h1, h2]; simp only [Finset.card_univ] at h3; omega
    obtain ⟨heven', Φ', t', hΦ'⟩ := ih (n - 2) (by omega) hcard' W' hnd' hmem' hsingle'
    refine ⟨by rcases heven' with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩, ?_⟩
    let fSign : ι → FreeGroup ι := fun c =>
      if c = a then (if sa then (FreeGroup.of a)⁻¹ else FreeGroup.of a)
      else if c = b then (if sb then (FreeGroup.of b)⁻¹ else FreeGroup.of b)
      else FreeGroup.of c
    let Ψ_sign : FreeGroup ι ≃* FreeGroup ι :=
      { toFun := FreeGroup.lift fSign
        invFun := FreeGroup.lift fSign
        left_inv := fun w => by
          have hcomp : (FreeGroup.lift fSign).comp (FreeGroup.lift fSign) = MonoidHom.id _ := by
            apply FreeGroup.ext_hom; intro c
            simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
            have hfc : FreeGroup.lift fSign (FreeGroup.of c) = fSign c := by simp
            rw [hfc]; dsimp [fSign]
            by_cases hca : c = a
            · subst hca; cases sa <;> simp [fSign]
            · by_cases hcb : c = b
              · subst hcb; cases sb <;> simp [fSign, hca]
              · simp [fSign, hca, hcb]
          exact DFunLike.congr_fun hcomp w
        right_inv := fun w => by
          have hcomp : (FreeGroup.lift fSign).comp (FreeGroup.lift fSign) = MonoidHom.id _ := by
            apply FreeGroup.ext_hom; intro c
            simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
            have hfc : FreeGroup.lift fSign (FreeGroup.of c) = fSign c := by simp
            rw [hfc]; dsimp [fSign]
            by_cases hca : c = a
            · subst hca; cases sa <;> simp [fSign]
            · by_cases hcb : c = b
              · subst hcb; cases sb <;> simp [fSign, hca]
              · simp [fSign, hca, hcb]
          exact DFunLike.congr_fun hcomp w
        map_mul' := fun w1 w2 => (FreeGroup.lift fSign).map_mul w1 w2 }
    have hfix_list : ∀ (L0 : List (ι × Bool)), (∀ z ∈ L0, z.1 ≠ a ∧ z.1 ≠ b) →
        ∀ (φ : FreeGroup ι →* FreeGroup ι), (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) →
        φ (evalWord L0) = evalWord L0 := by
      intro L0 hL0 φ hφ
      induction L0 with
      | nil => simp [evalWord]
      | cons z L0' ihL =>
        have hcons : evalWord (z :: L0') = evalLit z * evalWord L0' := by simp [evalWord]
        rw [hcons, map_mul]
        have hz := hL0 z List.mem_cons_self
        have hlit : φ (evalLit z) = evalLit z := by
          rcases z with ⟨zi, zb⟩; cases zb
          · exact hφ zi hz.1 hz.2
          · simp [evalLit, map_inv, hφ zi hz.1 hz.2]
        rw [hlit, ihL (fun w hw => hL0 w (List.mem_cons_of_mem _ hw))]
    have hP_blocks : ∀ z ∈ Y ++ X ++ V ++ U, z.1 ≠ a ∧ z.1 ≠ b := by
      intro z hz
      rw [← hW'_map] at hz
      rcases List.mem_map.mp hz with ⟨z', _, rfl⟩
      exact z'.1.2
    have hU_P : ∀ z ∈ U, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    have hV_P : ∀ z ∈ V, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    have hX_P : ∀ z ∈ X, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    have hY_P : ∀ z ∈ Y, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    let Ψ_handle := handleAutom a b hab (evalWord U) (evalWord V) (evalWord X)
      (hfix_list U hU_P) (hfix_list V hV_P) (hfix_list X hX_P)
    have hΨ1 : Ψ_sign (evalWord W1) =
        FreeGroup.of a * evalWord U * FreeGroup.of b * evalWord V *
        (FreeGroup.of a)⁻¹ * evalWord X * (FreeGroup.of b)⁻¹ * evalWord Y := by
      have hsign_fix : ∀ c, c ≠ a → c ≠ b → (Ψ_sign : FreeGroup ι →* FreeGroup ι) (FreeGroup.of c) = FreeGroup.of c := by
        intro c hca hcb; show FreeGroup.lift fSign (FreeGroup.of c) = FreeGroup.of c; simp [fSign, hca, hcb]
      change Ψ_sign.toMonoidHom (evalWord (Q ++ P)) = _
      rw [hQP]
      simp only [evalWord_append, map_mul]
      rw [hfix_list U hU_P Ψ_sign.toMonoidHom hsign_fix,
          hfix_list V hV_P Ψ_sign.toMonoidHom hsign_fix,
          hfix_list X hX_P Ψ_sign.toMonoidHom hsign_fix,
          hfix_list Y hY_P Ψ_sign.toMonoidHom hsign_fix]
      have ha_pos : Ψ_sign.toMonoidHom (evalWord [(a, sa)]) = FreeGroup.of a := by
        cases sa <;> simp [evalWord, evalLit, Ψ_sign, fSign]
      have ha_neg : Ψ_sign.toMonoidHom (evalWord [(a, !sa)]) = (FreeGroup.of a)⁻¹ := by
        cases sa <;> simp [evalWord, evalLit, Ψ_sign, fSign]
      have hb_pos : Ψ_sign.toMonoidHom (evalWord [(b, sb)]) = FreeGroup.of b := by
        cases sb <;> simp [evalWord, evalLit, Ψ_sign, fSign, hab.symm]
      have hb_neg : Ψ_sign.toMonoidHom (evalWord [(b, !sb)]) = (FreeGroup.of b)⁻¹ := by
        cases sb <;> simp [evalWord, evalLit, Ψ_sign, fSign, hab.symm]
      rw [ha_pos, ha_neg, hb_pos, hb_neg]
    have hΨ2 : Ψ_handle (Ψ_sign (evalWord W1)) =
        (evalWord X * evalWord V * evalWord U) *
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ *
          evalWord (Y ++ X ++ V ++ U)) *
        (evalWord X * evalWord V * evalWord U)⁻¹ := by
      rw [hΨ1]
      have hfixH : ∀ c, c ≠ a → c ≠ b → Ψ_handle.toMonoidHom (FreeGroup.of c) = FreeGroup.of c := by
        intro c hca hcb; simp [Ψ_handle, handleAutom, hca, hcb]
      have hHa : Ψ_handle.toMonoidHom (FreeGroup.of a) =
          (evalWord X * evalWord V * evalWord U) * FreeGroup.of a * (evalWord U)⁻¹ := by
        simp [Ψ_handle, handleAutom]
      have hHb : Ψ_handle.toMonoidHom (FreeGroup.of b) =
          FreeGroup.of b * (evalWord V * evalWord U)⁻¹ := by
        simp [Ψ_handle, handleAutom, hab.symm]
      change Ψ_handle.toMonoidHom _ = _
      simp only [map_mul, map_inv, hHa, hHb,
        hfix_list U hU_P Ψ_handle.toMonoidHom hfixH,
        hfix_list V hV_P Ψ_handle.toMonoidHom hfixH,
        hfix_list X hX_P Ψ_handle.toMonoidHom hfixH,
        hfix_list Y hY_P Ψ_handle.toMonoidHom hfixH,
        evalWord_append]
      group
    let g' := (n - 2) / 2
    have hg_eq : n / 2 = g' + 1 := by omega
    let shiftIdx : Fin g' × Bool → Fin (n / 2) × Bool := fun (i, s) =>
      (⟨i.1 + 1, by omega⟩, s)
    let shiftHom : FreeGroup (Fin g' × Bool) →* FreeGroup (Fin (n / 2) × Bool) :=
      FreeGroup.map shiftIdx
    let t_shift : FreeGroup (Fin (n / 2) × Bool) := shiftHom t'
    let a0 : FreeGroup (Fin (n / 2) × Bool) := FreeGroup.of (⟨0, by omega⟩, false)
    let b0 : FreeGroup (Fin (n / 2) × Bool) := FreeGroup.of (⟨0, by omega⟩, true)
    let toFin : FreeGroup ι →* FreeGroup (Fin (n / 2) × Bool) :=
      FreeGroup.lift fun c =>
        if hca : c = a then t_shift * a0 * t_shift⁻¹
        else if hcb : c = b then t_shift * b0 * t_shift⁻¹
        else shiftHom (Φ' (FreeGroup.of ⟨c, hca, hcb⟩))
    let fromFin : FreeGroup (Fin (n / 2) × Bool) →* FreeGroup ι :=
      FreeGroup.lift fun (i, s) =>
        if hi : i.1 = 0 then
          (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
            (if s then FreeGroup.of b else FreeGroup.of a) *
            (FreeGroup.map Subtype.val (Φ'.symm t'))
        else
          FreeGroup.map Subtype.val (Φ'.symm (FreeGroup.of (⟨i.1 - 1, by omega⟩, s)))
    have hto_sub : ∀ w : FreeGroup ι', toFin (FreeGroup.map Subtype.val w) = shiftHom (Φ' w) := by
      have hcomp : toFin.comp (FreeGroup.map Subtype.val) = shiftHom.comp Φ'.toMonoidHom := by
        apply FreeGroup.ext_hom; intro c
        simp [toFin, c.2.1, c.2.2]
      exact fun w => DFunLike.congr_fun hcomp w
    have hfrom_shift : ∀ w : FreeGroup (Fin g' × Bool),
        fromFin (shiftHom w) = FreeGroup.map Subtype.val (Φ'.symm w) := by
      have hcomp : fromFin.comp shiftHom = (FreeGroup.map Subtype.val).comp Φ'.symm.toMonoidHom := by
        apply FreeGroup.ext_hom; rintro ⟨i, s⟩
        simp [shiftHom, shiftIdx, fromFin]
      exact fun w => DFunLike.congr_fun hcomp w
    have hlr : ∀ w : FreeGroup ι, fromFin (toFin w) = w := by
      have hcomp : fromFin.comp toFin = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro c
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        by_cases hca : c = a
        · subst hca
          have h1 : toFin (FreeGroup.of c) = t_shift * a0 * t_shift⁻¹ := by simp [toFin]
          rw [h1, map_mul, map_mul, map_inv, hfrom_shift t']
          have ha0 : fromFin a0 = (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
              FreeGroup.of c * FreeGroup.map Subtype.val (Φ'.symm t') := by simp [fromFin, a0]
          rw [ha0]; group
        · by_cases hcb : c = b
          · subst hcb
            have h1 : toFin (FreeGroup.of c) = t_shift * b0 * t_shift⁻¹ := by simp [toFin, hca]
            rw [h1, map_mul, map_mul, map_inv, hfrom_shift t']
            have hb0 : fromFin b0 = (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
                FreeGroup.of c * FreeGroup.map Subtype.val (Φ'.symm t') := by simp [fromFin, b0]
            rw [hb0]; group
          · have h1 : toFin (FreeGroup.of c) = shiftHom (Φ' (FreeGroup.of ⟨c, hca, hcb⟩)) := by
              simp [toFin, hca, hcb]
            rw [h1, hfrom_shift, Φ'.symm_apply_apply]; simp
      exact fun w => DFunLike.congr_fun hcomp w
    have hrl : ∀ w : FreeGroup (Fin (n / 2) × Bool), toFin (fromFin w) = w := by
      have hcomp : toFin.comp fromFin = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; rintro ⟨i, s⟩
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        by_cases hi : i.1 = 0
        · have hfi : fromFin (FreeGroup.of (i, s)) =
              (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
              (if s then FreeGroup.of b else FreeGroup.of a) *
              (FreeGroup.map Subtype.val (Φ'.symm t')) := by simp [fromFin, hi]
          rw [hfi, map_mul, map_mul, map_inv, hto_sub, Φ'.apply_symm_apply]
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
          cases s
          · have hta : toFin (FreeGroup.of a) = t_shift * a0 * t_shift⁻¹ := by simp [toFin]
            simp only [Bool.false_eq_true, ite_false, hta, t_shift, a0, hi_eq]; group
          · have htb : toFin (FreeGroup.of b) = t_shift * b0 * t_shift⁻¹ := by simp [toFin, hab.symm]
            simp only [ite_true, htb, t_shift, b0, hi_eq]; group
        · have hfi : fromFin (FreeGroup.of (i, s)) =
              FreeGroup.map Subtype.val (Φ'.symm (FreeGroup.of (⟨i.1 - 1, by omega⟩, s))) := by
            simp [fromFin, hi]
          rw [hfi, hto_sub, Φ'.apply_symm_apply]
          simp only [shiftHom, FreeGroup.map.of, shiftIdx]
          have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
          have hi_lt : i.1 < n / 2 := i.2
          have hidx_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp; omega)
          rw [hidx_eq]
      exact fun w => DFunLike.congr_fun hcomp w
    let Ψ_ext : FreeGroup ι ≃* FreeGroup (Fin (n / 2) × Bool) :=
      { toFun := toFin, invFun := fromFin, left_inv := hlr, right_inv := hrl,
        map_mul' := fun w1 w2 => toFin.map_mul w1 w2 }
    let Φ : FreeGroup ι ≃* FreeGroup (Fin (n / 2) × Bool) := (Ψ_sign.trans Ψ_handle).trans Ψ_ext
    have hW'_eval : FreeGroup.map Subtype.val (evalWord W') = evalWord (Y ++ X ++ V ++ U) := by
      rw [← hW'_map]
      unfold evalWord
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨⟨ci, hc⟩, s⟩ _
      cases s <;> simp [evalLit]
    have hrel_split : a0 * b0 * a0⁻¹ * b0⁻¹ * shiftHom (surfaceRelator g') = surfaceRelator (n / 2) := by
      unfold surfaceRelator
      rw [map_list_prod, List.map_ofFn]
      have hlist : (List.ofFn fun i : Fin (n / 2) =>
          FreeGroup.of (i, false) * FreeGroup.of (i, true) *
          (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹) =
          (a0 * b0 * a0⁻¹ * b0⁻¹) ::
          (List.ofFn (shiftHom ∘ fun i : Fin g' =>
            FreeGroup.of (i, false) * FreeGroup.of (i, true) *
            (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹)) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          cases i with
          | zero => simp [a0, b0]
          | succ i =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ, Function.comp_def, map_mul, map_inv,
              shiftHom, FreeGroup.map.of, shiftIdx]
      rw [hlist, List.prod_cons]
    have hW_conj : evalWord W = evalWord P * evalWord W1 * (evalWord P)⁻¹ := by
      have : evalWord W = evalWord P * evalWord Q := by rw [hPQ, evalWord_append]
      have h1 : evalWord W1 = evalWord Q * evalWord P := evalWord_append Q P
      rw [this, h1]; group
    refine ⟨Φ, Φ (evalWord P) * Ψ_ext (evalWord X * evalWord V * evalWord U) * t_shift, ?_⟩
    rw [hW_conj, map_mul, map_mul, map_inv]
    have hΦW1 : Φ (evalWord W1) =
        Ψ_ext (evalWord X * evalWord V * evalWord U) * t_shift * surfaceRelator (n / 2) *
        (Ψ_ext (evalWord X * evalWord V * evalWord U) * t_shift)⁻¹ := by
      change Ψ_ext (Ψ_handle (Ψ_sign (evalWord W1))) = _
      rw [hΨ2, map_mul, map_mul, map_inv]
      have hmid : Ψ_ext (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ *
          evalWord (Y ++ X ++ V ++ U)) = t_shift * surfaceRelator (n / 2) * t_shift⁻¹ := by
        rw [← hW'_eval, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
        change toFin (FreeGroup.of a) * toFin (FreeGroup.of b) * (toFin (FreeGroup.of a))⁻¹ *
            (toFin (FreeGroup.of b))⁻¹ * toFin (FreeGroup.map Subtype.val (evalWord W')) = _
        have hta : toFin (FreeGroup.of a) = t_shift * a0 * t_shift⁻¹ := by simp [toFin]
        have htb : toFin (FreeGroup.of b) = t_shift * b0 * t_shift⁻¹ := by simp [toFin, hab.symm]
        rw [hta, htb, hto_sub, hΦ', map_mul, map_mul, map_inv]
        conv_rhs => rw [← hrel_split]
        dsimp only [t_shift, g']
        group
      rw [hmid]; group
    rw [hΦW1]; group


end Brahana

/-! ### Part 4: Glue — From Single-Cycle Ribbon & Cycle Merging to Even-Genus Surface Group -/

section FinalGlue

lemma surfaceGroup_zero_subsingleton' : Subsingleton (surfaceGroup 0) := by
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  have hx : x = 1 := by
    induction x using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  have hy : y = 1 := by
    induction y using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  rw [hx, hy]

lemma even_card_of_fpf_involution {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x) :
    Even (Fintype.card α) := by
  have h := involution_numCycles p hp_inv
  have hfix : (Finset.univ.filter fun x : α => p x = x).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; exact hp_fix x
  rw [hfix, add_zero] at h
  exact ⟨numCycles p, by omega⟩

lemma ribbon_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x)
    (hsingle : IsSingleCycle (p.trans σ)) (hcard : Fintype.card α = 2) :
    numCycles σ = 2 ∧ Nonempty (RibbonGroup p σ ≃* surfaceGroup 0) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  have hpair : ({x, p x} : Finset α) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair (hp_fix x).symm, Finset.card_univ, hcard]
  have hcases : ∀ y : α, y = x ∨ y = p x := by
    intro y
    have hy : y ∈ ({x, p x} : Finset α) := hpair.symm ▸ Finset.mem_univ y
    simpa using hy
  have hσ_id : ∀ y : α, σ y = y := by
    have hpx : (p.trans σ) x = p x := by
      rcases hcases ((p.trans σ) x) with h | h
      · exfalso
        obtain ⟨n, hn⟩ := hsingle x (p x)
        have hiter : (p.trans σ)^[n] x = x := Function.IsFixedPt.iterate h n
        exact hp_fix x (hn.symm.trans hiter)
      · exact h
    have hσpx : σ (p x) = p x := hpx
    have hσx : σ x = x := by
      rcases hcases (σ x) with h | h
      · exact h
      · exfalso
        exact hp_fix x (σ.injective (h.trans hσpx.symm)).symm
    intro y
    rcases hcases y with rfl | rfl
    · exact hσx
    · exact hσpx
  have horb : ∀ y : α, orbitFinset σ y = {y} := by
    intro y; ext z
    rw [mem_orbitFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      exact Function.IsFixedPt.iterate (hσ_id y) n
    · rintro rfl; exact ⟨0, rfl⟩
  have hnum : numCycles σ = 2 := by
    unfold numCycles
    have : Finset.univ.image (orbitFinset σ) = Finset.univ.image (fun y : α => ({y} : Finset α)) :=
      Finset.image_congr fun y _ => horb y
    rw [this, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, hcard]
  have hsub : Subsingleton (RibbonGroup p σ) := by
    have hgen1 : ∀ y : α, (PresentedGroup.of y : RibbonGroup p σ) = 1 := by
      intro y
      have hcw := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inr ⟨y, rfl⟩)
      have hmp : Function.minimalPeriod σ y = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (hσ_id y)
      have hcw_eq : cycleWord σ y = FreeGroup.of y := by
        unfold cycleWord
        rw [hmp]
        simp
      rw [hcw_eq] at hcw
      exact hcw
    have hmk1 : ∀ w : FreeGroup α, PresentedGroup.mk (ribbonRels p σ) w = 1 := by
      intro w
      induction w using FreeGroup.induction_on with
      | C1 => exact map_one _
      | of y => exact hgen1 y
      | inv_of y => rw [map_inv]; exact (congrArg Inv.inv (hgen1 y)).trans inv_one
      | mul w1 w2 ih1 ih2 => rw [map_mul, ih1, ih2, mul_one]
    constructor
    intro a b
    induction a using QuotientGroup.induction_on with | H w1 =>
    induction b using QuotientGroup.induction_on with | H w2 =>
    exact (hmk1 w1).trans (hmk1 w2).symm
  haveI : Subsingleton (RibbonGroup p σ) := hsub
  haveI : Subsingleton (surfaceGroup 0) := surfaceGroup_zero_subsingleton'
  exact ⟨hnum, ⟨{
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => by simp }⟩⟩

lemma isSingleCycle_of_numCycles_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h : numCycles σ = 1) : IsSingleCycle σ := by
  intro x y
  have h1 : (Finset.univ.image (orbitFinset σ)).card = 1 := h
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp h1
  have hx : orbitFinset σ x = S := by
    have : orbitFinset σ x ∈ ({S} : Finset (Finset α)) := hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact Finset.mem_singleton.mp this
  have hy : orbitFinset σ y = S := by
    have : orbitFinset σ y ∈ ({S} : Finset (Finset α)) := hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)
    exact Finset.mem_singleton.mp this
  have : y ∈ orbitFinset σ x := by rw [hx, ← hy]; exact self_mem_orbitFinset σ y
  exact mem_orbitFinset.mp this

lemma ribbon_single_cycle_to_surface {α : Type*} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x)
    (hsingle : IsSingleCycle (p.trans σ)) (hV : numCycles σ = 1) :
    ∃ g : ℕ, 2 * g + 1 = Fintype.card α / 2 + 1 ∧
      Nonempty (RibbonGroup p σ ≃* surfaceGroup g) := by
  classical
  have hσ_single : IsSingleCycle σ := isSingleCycle_of_numCycles_eq_one σ hV
  have hne : Nonempty α := by
    have hcard_pos : 0 < (Finset.univ.image (orbitFinset σ)).card := by
      have h1 : (Finset.univ.image (orbitFinset σ)).card = 1 := hV
      omega
    obtain ⟨_, hmem⟩ := Finset.card_pos.mp hcard_pos
    rcases Finset.mem_image.mp hmem with ⟨x₀, _, _⟩
    exact ⟨x₀⟩
  obtain ⟨x₀⟩ := hne
  let eFin : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let ι := { x : α // eFin x < eFin (p x) }
  let eLit : α ≃ ι × Bool :=
    { toFun := fun x =>
        if h : eFin x < eFin (p x) then (⟨x, h⟩, false)
        else (⟨p x, by
          rw [hp_inv]
          have hne_fin : eFin x ≠ eFin (p x) := fun heq => hp_fix x (eFin.injective heq).symm
          exact lt_of_le_of_ne (le_of_not_gt h) hne_fin.symm⟩, true)
      invFun := fun z => if z.2 then p z.1.1 else z.1.1
      left_inv := fun x => by
        by_cases h : eFin x < eFin (p x)
        · simp [h]
        · simp [h, hp_inv]
      right_inv := fun z => by
        rcases z with ⟨⟨x, hx⟩, s⟩
        cases s with
        | false => simp [hx]
        | true =>
          have hnot : ¬ eFin (p x) < eFin x := not_lt.mpr (le_of_lt hx)
          simp [hp_inv, hnot] }
  have heLit_p : ∀ x : α, eLit (p x) = flipLit (eLit x) := by
    intro x
    by_cases h : eFin x < eFin (p x)
    · have hnot : ¬ eFin (p x) < eFin x := not_lt.mpr (le_of_lt h)
      simp [eLit, flipLit, hp_inv, h, hnot]
    · have hlt : eFin (p x) < eFin (p (p x)) := by
        rw [hp_inv]
        have hne_fin : eFin x ≠ eFin (p x) := fun heq => hp_fix x (eFin.injective heq).symm
        exact lt_of_le_of_ne (le_of_not_gt h) hne_fin.symm
      simp [eLit, flipLit, h, hlt]
  have hcard_lit : Fintype.card α = 2 * Fintype.card ι := by
    have h1 := Fintype.card_congr eLit
    simp only [Fintype.card_prod, Fintype.card_bool] at h1
    omega
  have hmp_x0 : Function.minimalPeriod σ x₀ = Fintype.card α := by
    rw [minimalPeriod_eq_card_orbitFinset]
    have : orbitFinset σ x₀ = Finset.univ := by
      ext y; simp only [mem_orbitFinset, Finset.mem_univ, iff_true]
      exact hσ_single x₀ y
    rw [this, Finset.card_univ]
  have hpos_card : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
  let W : List (ι × Bool) := List.ofFn fun i : Fin (Fintype.card α) => eLit (σ^[i.1] x₀)
  have hW_len : W.length = Fintype.card α := by simp [W]
  have hnd : W.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [W, List.getElem_ofFn] at hij
    have heq := eLit.injective hij
    have hi : i.1 < Function.minimalPeriod σ x₀ := by rw [hmp_x0]; simpa [W] using i.2
    have hj : j.1 < Function.minimalPeriod σ x₀ := by rw [hmp_x0]; simpa [W] using j.2
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hi hj heq)
  have hmem : ∀ z : ι × Bool, z ∈ W := by
    intro z
    obtain ⟨n, hn⟩ := hσ_single x₀ (eLit.symm z)
    have hper : Function.IsPeriodicPt σ (Fintype.card α) x₀ := by
      rw [← hmp_x0]; exact Function.isPeriodicPt_minimalPeriod (⇑σ) x₀
    have hmod : σ^[n % Fintype.card α] x₀ = σ^[n] x₀ := by
      have hdiv : n = n % Fintype.card α + (n / Fintype.card α) * Fintype.card α := by
        have := Nat.div_add_mod n (Fintype.card α); ring_nf at this ⊢; omega
      conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
      rw [Function.IsFixedPt.iterate hper (n / Fintype.card α)]
    have hlt : n % Fintype.card α < W.length := by rw [hW_len]; exact Nat.mod_lt n hpos_card
    have hget : W[n % Fintype.card α]'hlt = z := by
      simp only [W, List.getElem_ofFn, hmod, hn, eLit.apply_symm_apply]
    rw [← hget]
    exact List.getElem_mem hlt
  have hnext : ∀ x : α, listNext W hnd hmem (eLit x) = eLit (σ x) := by
    intro x
    obtain ⟨n, hn⟩ := hσ_single x₀ x
    have hper : Function.IsPeriodicPt σ (Fintype.card α) x₀ := by
      rw [← hmp_x0]; exact Function.isPeriodicPt_minimalPeriod (⇑σ) x₀
    set r := n % Fintype.card α
    have hr_lt : r < W.length := by rw [hW_len]; exact Nat.mod_lt n hpos_card
    have hx_eq : σ^[r] x₀ = x := by
      have hdiv : n = r + (n / Fintype.card α) * Fintype.card α := by
        have := Nat.div_add_mod n (Fintype.card α); ring_nf at this ⊢; omega
      rw [← hn]
      conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
      rw [Function.IsFixedPt.iterate hper (n / Fintype.card α)]
    have hget_r : W[r]'hr_lt = eLit x := by simp [W, hx_eq]
    rw [← hget_r, listNext_getElem W hnd hmem r hr_lt]
    simp only [W, List.getElem_ofFn, List.length_ofFn]
    have hmod_step : σ^[(r + 1) % Fintype.card α] x₀ = σ (σ^[r] x₀) := by
      by_cases hlast : r + 1 = Fintype.card α
      · rw [hlast, Nat.mod_self, Function.iterate_zero_apply]
        have hsucc : r.succ = Fintype.card α := hlast
        conv_rhs => rw [← Function.iterate_succ_apply' σ r x₀, hsucc]
        exact hper.symm
      · have hlt1 : r + 1 < Fintype.card α := by omega
        rw [Nat.mod_eq_of_lt hlt1, Function.iterate_succ_apply']
    rw [hmod_step, hx_eq]
  have hwc_conj : ∀ x : α, wordCorner W hnd hmem (eLit x) = eLit ((p.trans σ) x) := by
    intro x
    change listNext W hnd hmem (flipLit (eLit x)) = eLit (σ (p x))
    rw [← heLit_p x, hnext (p x)]
  have hwc_single : IsSingleCycle (wordCorner W hnd hmem) := by
    have hiter : ∀ m x, (wordCorner W hnd hmem)^[m] (eLit x) = eLit ((p.trans σ)^[m] x) := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hwc_conj]
    intro z1 z2
    obtain ⟨m, hm⟩ := hsingle (eLit.symm z1) (eLit.symm z2)
    refine ⟨m, ?_⟩
    have := hiter m (eLit.symm z1)
    rw [eLit.apply_symm_apply, hm, eLit.apply_symm_apply] at this
    exact this
  obtain ⟨heven_ι, Φ, t, hΦ⟩ := brahana_normalize (Fintype.card ι) rfl W hnd hmem hwc_single
  let g := Fintype.card ι / 2
  have hg_arith : 2 * g + 1 = Fintype.card α / 2 + 1 := by
    rcases heven_ι with ⟨k, hk⟩
    omega
  -- Now construct `RibbonGroup p σ ≃* PresentedGroup surfRels` (= `surfaceGroup g`)
  let surfRels : Set (FreeGroup (Fin g × Bool)) := {surfaceRelator g}
  let liftα : FreeGroup α →* FreeGroup ι := FreeGroup.lift (fun x => evalLit (eLit x))
  have hliftα_cw0 : liftα (cycleWord σ x₀) = evalWord W := by
    unfold cycleWord evalWord
    rw [map_list_prod, List.map_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [W, hmp_x0]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Function.comp_def, List.getElem_map, W, liftα]
      simp
  let toSurf_gen : α → PresentedGroup surfRels := fun x =>
    PresentedGroup.mk surfRels (Φ (evalLit (eLit x)))
  have htoSurf_lift : ∀ w : FreeGroup α,
      FreeGroup.lift toSurf_gen w = PresentedGroup.mk surfRels (Φ (liftα w)) := by
    have hcomp : FreeGroup.lift toSurf_gen =
        (PresentedGroup.mk surfRels).comp (Φ.toMonoidHom.comp liftα) := by
      apply FreeGroup.ext_hom; intro x
      simp [toSurf_gen, liftα]
    exact fun w => DFunLike.congr_fun hcomp w
  have htoSurf_rels : ∀ r ∈ ribbonRels p σ, FreeGroup.lift toSurf_gen r = 1 := by
    intro r hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [htoSurf_lift, map_mul, map_mul, map_mul]
      have h1 : liftα (FreeGroup.of k) = evalLit (eLit k) := by simp [liftα]
      have h2 : liftα (FreeGroup.of (p k)) = evalLit (flipLit (eLit k)) := by
        simp [liftα, heLit_p k]
      rw [h1, h2, ← map_mul, ← map_mul]
      have hmul : evalLit (eLit k) * evalLit (flipLit (eLit k)) = 1 := by
        rcases eLit k with ⟨i, s⟩; cases s <;> simp [evalLit, flipLit]
      rw [hmul, map_one, map_one]
    · obtain ⟨n, hn⟩ := hσ_single x₀ k
      rw [← hn]
      have hconj_cw : PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ (σ^[n] x₀)))) = 1 := by
        have hrel1 : PresentedGroup.mk surfRels (surfaceRelator g) = 1 :=
          PresentedGroup.one_of_mem (Set.mem_singleton _)
        have hbase : PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ x₀))) = 1 := by
          rw [hliftα_cw0, hΦ, map_mul, map_mul, map_inv, hrel1]
          group
        have hstep_cw : ∀ y : α,
            PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ y))) = 1 →
            PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ (σ y)))) = 1 := by
          intro y hy
          have hm1 : Function.minimalPeriod σ y = Function.minimalPeriod σ (σ y) :=
            (minimalPeriod_apply σ y).symm
          have hpos_m : 0 < Function.minimalPeriod σ y :=
            Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ y)
          have hcw_rel : cycleWord σ (σ y) = (FreeGroup.of y)⁻¹ * cycleWord σ y * FreeGroup.of y := by
            set m := Function.minimalPeriod σ y with hm_def
            let tail : List (FreeGroup α) :=
              List.ofFn fun i : Fin (m - 1) => FreeGroup.of (σ^[i.1 + 1] y)
            have h1 : cycleWord σ y = FreeGroup.of y * tail.prod := by
              unfold cycleWord
              have hl : (List.ofFn fun i : Fin m => FreeGroup.of (σ^[i.1] y)) =
                  FreeGroup.of y :: tail := by
                apply List.ext_getElem
                · simp [tail]; omega
                · intro i h1 h2
                  cases i with
                  | zero => simp
                  | succ i => simp [tail]
              rw [hl, List.prod_cons]
            have h2 : cycleWord σ (σ y) = tail.prod * FreeGroup.of y := by
              unfold cycleWord
              have hl : (List.ofFn fun i : Fin (Function.minimalPeriod σ (σ y)) =>
                  FreeGroup.of (σ^[i.1] (σ y))) = tail ++ [FreeGroup.of y] := by
                apply List.ext_getElem
                · simp [tail, ← hm1]; omega
                · intro i h1 h2
                  rw [List.getElem_ofFn]
                  by_cases hlt : i < m - 1
                  · rw [List.getElem_append_left (by simp [tail]; exact hlt)]
                    simp [tail, Function.iterate_succ_apply]
                  · have hi : i = m - 1 := by simp [tail] at h2; omega
                    rw [List.getElem_append_right (by simp [tail]; omega)]
                    have hsub0 : i - tail.length = 0 := by simp [tail]; omega
                    simp only [hsub0, List.getElem_singleton]
                    rw [← Function.iterate_succ_apply σ i y]
                    have him : i.succ = Function.minimalPeriod σ y := by omega
                    rw [him]
                    exact congrArg FreeGroup.of (Function.isPeriodicPt_minimalPeriod (⇑σ) y)
              rw [hl, List.prod_append, List.prod_singleton]
            rw [h1, h2]; group
          simp only [hcw_rel, map_mul, map_inv, hy]
          group
        clear hn
        induction n with
        | zero => exact hbase
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hstep_cw _ ih
      rw [htoSurf_lift]
      exact hconj_cw
  let toSurf : RibbonGroup p σ →* PresentedGroup surfRels := PresentedGroup.toGroup htoSurf_rels
  let liftι : FreeGroup ι →* RibbonGroup p σ := FreeGroup.lift (fun i => PresentedGroup.of i.1)
  have hliftι_lit : ∀ x : α, liftι (evalLit (eLit x)) = PresentedGroup.of x := by
    intro x
    dsimp [eLit]
    split_ifs with h
    · simp [evalLit, liftι]
    · simp only [evalLit, ite_true, map_inv, liftι]
      change (PresentedGroup.of (p x) : RibbonGroup p σ)⁻¹ = PresentedGroup.of x
      have hpair : (PresentedGroup.of (p x) : RibbonGroup p σ) * PresentedGroup.of x = 1 := by
        have hrel := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inl ⟨p x, rfl⟩)
        rw [hp_inv, map_mul] at hrel; exact hrel
      exact inv_eq_of_mul_eq_one_right hpair
  have hliftι_liftα : ∀ w : FreeGroup α, liftι (liftα w) = PresentedGroup.mk (ribbonRels p σ) w := by
    have hcomp : liftι.comp liftα = PresentedGroup.mk (ribbonRels p σ) := by
      apply FreeGroup.ext_hom; intro x
      simp only [MonoidHom.comp_apply]
      have h1 : liftα (FreeGroup.of x) = evalLit (eLit x) := by simp [liftα]
      rw [h1]
      exact hliftι_lit x
    exact fun w => DFunLike.congr_fun hcomp w
  let fromSurf_gen : Fin g × Bool → RibbonGroup p σ := fun j =>
    liftι (Φ.symm (FreeGroup.of j))
  have hfromSurf_lift : ∀ w : FreeGroup (Fin g × Bool),
      FreeGroup.lift fromSurf_gen w = liftι (Φ.symm w) := by
    have hcomp : FreeGroup.lift fromSurf_gen = liftι.comp Φ.symm.toMonoidHom := by
      apply FreeGroup.ext_hom; intro j
      simp [fromSurf_gen]
    exact fun w => DFunLike.congr_fun hcomp w
  have hfromSurf_rels : ∀ r ∈ surfRels, FreeGroup.lift fromSurf_gen r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr, hfromSurf_lift]
    have hrel_pre : surfaceRelator g = t⁻¹ * Φ (evalWord W) * t := by
      dsimp only [g]; rw [hΦ]; group
    have hcw1 : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x₀) = 1 :=
      PresentedGroup.one_of_mem (Or.inr ⟨x₀, rfl⟩)
    simp only [hrel_pre, map_mul, map_inv, Φ.symm_apply_apply, ← hliftα_cw0, hliftι_liftα, hcw1]
    group
  let fromSurf : PresentedGroup surfRels →* RibbonGroup p σ := PresentedGroup.toGroup hfromSurf_rels
  have hfromSurf_mk : ∀ w : FreeGroup (Fin g × Bool),
      fromSurf (PresentedGroup.mk surfRels w) = liftι (Φ.symm w) := by
    intro w
    change FreeGroup.lift fromSurf_gen w = liftι (Φ.symm w)
    exact hfromSurf_lift w
  have hlr : ∀ u : RibbonGroup p σ, fromSurf (toSurf u) = u := by
    have hcomp : fromSurf.comp toSurf = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have h1 : toSurf (PresentedGroup.of x) = PresentedGroup.mk surfRels (Φ (evalLit (eLit x))) :=
        PresentedGroup.toGroup.of htoSurf_rels
      rw [h1, hfromSurf_mk, Φ.symm_apply_apply, hliftι_lit]
    exact fun u => DFunLike.congr_fun hcomp u
  have hrl : ∀ u : PresentedGroup surfRels, toSurf (fromSurf u) = u := by
    have hcomp : toSurf.comp fromSurf = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro j
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have h1 : fromSurf (PresentedGroup.of j) = liftι (Φ.symm (FreeGroup.of j)) :=
        PresentedGroup.toGroup.of hfromSurf_rels
      rw [h1]
      have hto_ι : ∀ w : FreeGroup ι, toSurf (liftι w) = PresentedGroup.mk surfRels (Φ w) := by
        have hc : toSurf.comp liftι = (PresentedGroup.mk surfRels).comp Φ.toMonoidHom := by
          apply FreeGroup.ext_hom; intro i
          simp only [MonoidHom.comp_apply]
          have hi1 : liftι (FreeGroup.of i) = PresentedGroup.of i.1 := by simp [liftι]
          rw [hi1]
          have hi2 : toSurf (PresentedGroup.of i.1) = PresentedGroup.mk surfRels (Φ (evalLit (eLit i.1))) :=
            PresentedGroup.toGroup.of htoSurf_rels
          rw [hi2]
          have he : eLit i.1 = (i, false) := by simp [eLit, i.2]
          rw [he]; rfl
        exact fun w => DFunLike.congr_fun hc w
      rw [hto_ι, Φ.apply_symm_apply]; rfl
    exact fun u => DFunLike.congr_fun hcomp u
  have hiso : RibbonGroup p σ ≃* PresentedGroup surfRels :=
    { toFun := toSurf, invFun := fromSurf, left_inv := hlr, right_inv := hrl,
      map_mul' := fun a b => toSurf.map_mul a b }
  exact ⟨g, hg_arith, ⟨hiso⟩⟩

theorem ribbon_to_surface :
    ∀ (v : ℕ) {α : Type} [Fintype α] [DecidableEq α]
      (p σ : Equiv.Perm α),
      numCycles σ = v →
      1 ≤ v →
      (∀ x, p (p x) = x) →
      (∀ x, p x ≠ x) →
      IsSingleCycle (p.trans σ) →
      ∃ g : ℕ, 2 * g + v = Fintype.card α / 2 + 1 ∧
        Nonempty (RibbonGroup p σ ≃* surfaceGroup g) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro α _ _ p σ hv hv1 hp_inv hp_fix hsingle
    by_cases hv_eq1 : v = 1
    · subst hv_eq1
      exact ribbon_single_cycle_to_surface p σ hp_inv hp_fix hsingle hv
    · have hv2 : 2 ≤ numCycles σ := by omega
      have hev := even_card_of_fpf_involution p hp_inv hp_fix
      have hcard_pos : 0 < Fintype.card α := by
        by_contra h0
        have h0' : Fintype.card α = 0 := by omega
        haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h0'
        have : numCycles σ = 0 := by simp [numCycles]
        omega
      by_cases hcard2 : Fintype.card α = 2
      · obtain ⟨hnum2, hiso⟩ := ribbon_card_two p σ hp_inv hp_fix hsingle hcard2
        refine ⟨0, by omega, hiso⟩
      · have hcard4 : 4 ≤ Fintype.card α := by
          rcases hev with ⟨k, hk⟩
          omega
        obtain ⟨α', _, _, p', σ', hcard', hnum', hp'_inv, hp'_fix, hsingle', ⟨e1⟩⟩ :=
          ribbon_merge_step p σ hp_inv hp_fix hsingle hv2 hcard4
        obtain ⟨g, hgarith, ⟨e2⟩⟩ :=
          ih (numCycles σ') (by omega) p' σ' rfl (by omega) hp'_inv hp'_fix hsingle'
        refine ⟨g, ?_, ⟨e1.trans e2⟩⟩
        rcases hev with ⟨k, hk⟩
        omega

theorem combinatorial_even_genus :
    ∀ (E : ℕ) (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))),
      (∀ k, p (p k) = k) →
      (∀ k, p k ≠ k) →
      (∀ k, p (antipode hE k) = antipode hE (p k)) →
      HasOneAntipodalFixed hE p →
      ∃ g : ℕ, Even g ∧ Nonempty (SidePairingGroup hE p ≃* surfaceGroup g) := by
  intro E hE p hp_inv hp_fix hp_anti hone
  have hsingle : IsSingleCycle (p.trans (cornerPerm hE p)) := by
    have heq : p.trans (cornerPerm hE p) = nextSide hE := by
      ext k; simp [cornerPerm, hp_inv]
    rw [heq]
    exact nextSide_isSingleCycle hE
  have hV_pos : 1 ≤ numCycles (cornerPerm hE p) := by
    have hmem : orbitFinset (cornerPerm hE p) ⟨0, by omega⟩ ∈
        Finset.univ.image (orbitFinset (cornerPerm hE p)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  obtain ⟨g, hgarith, hiso⟩ :=
    ribbon_to_surface (numCycles (cornerPerm hE p)) p (cornerPerm hE p) rfl hV_pos hp_inv hp_fix hsingle
  rw [Fintype.card_fin] at hgarith
  have hdiv4 := antipodal_parity_dvd_four hE p hp_inv hp_fix hp_anti hone
  have h2g : (2 : ℤ) * (g : ℤ) = (E : ℤ) + 1 - (numCycles (cornerPerm hE p) : ℤ) := by omega
  rw [← h2g] at hdiv4
  rcases hdiv4 with ⟨m, hm⟩
  have hgeven : Even g := ⟨m.toNat, by omega⟩
  exact ⟨g, hgeven, hiso⟩

end FinalGlue


end OMA.P_mo_442186_c2_R1_H2_R1_H1

theorem mo442186_sol_h21 : OMA.R_mo_442186_c2_R1_H2_R1.H1 :=
  OMA.P_mo_442186_c2_R1_H2_R1_H1.combinatorial_even_genus
end OMAWrapH21

section OMAWrapH221

-- Credit: @bigdegenenergy

open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open OMA.R_mo_442186_c2_R1_H2_R1
open OMA.R_mo_442186_c2_R1_H2_R1_H2_R2
open scoped Quaternion TensorProduct NumberField Matrix

namespace OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H1

noncomputable section

abbrev QAlg (p : ℕ) := QuaternionAt ℚ ((p : ℚ), (-2 : ℚ))

/-! ### Section 1: SU(1,1), PSU(1,1), Disk action, and Klein coordinates -/

structure SU11 where
  α : ℂ
  β : ℂ
  det_eq : Complex.normSq α - Complex.normSq β = 1

namespace SU11

private lemma ext {a b : SU11} (hα : a.α = b.α) (hβ : a.β = b.β) : a = b := by
  cases a; cases b; congr

private lemma normSq_mul_sub (α₁ β₁ α₂ β₂ : ℂ) :
    Complex.normSq (α₁ * α₂ + β₁ * star β₂) - Complex.normSq (α₁ * β₂ + β₁ * star α₂) =
      (Complex.normSq α₁ - Complex.normSq β₁) * (Complex.normSq α₂ - Complex.normSq β₂) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

instance : One SU11 := ⟨⟨1, 0, by simp⟩⟩

instance : Mul SU11 :=
  ⟨fun g h => ⟨g.α * h.α + g.β * star h.β, g.α * h.β + g.β * star h.α, by
    rw [normSq_mul_sub, g.det_eq, h.det_eq, mul_one]⟩⟩

instance : Inv SU11 :=
  ⟨fun g => ⟨star g.α, -g.β, by simp [Complex.normSq_conj, g.det_eq]⟩⟩

@[simp] lemma one_α : (1 : SU11).α = 1 := rfl
@[simp] lemma one_β : (1 : SU11).β = 0 := rfl
@[simp] lemma mul_α (g h : SU11) : (g * h).α = g.α * h.α + g.β * star h.β := rfl
@[simp] lemma mul_β (g h : SU11) : (g * h).β = g.α * h.β + g.β * star h.α := rfl
@[simp] lemma inv_α (g : SU11) : g⁻¹.α = star g.α := rfl
@[simp] lemma inv_β (g : SU11) : g⁻¹.β = -g.β := rfl

instance : Group SU11 where
  mul_assoc a b c := by
    apply SU11.ext <;> simp [mul_add, add_mul, mul_assoc] <;> ring
  one_mul a := by apply SU11.ext <;> simp
  mul_one a := by apply SU11.ext <;> simp
  inv_mul_cancel a := by
    apply SU11.ext
    · simp only [mul_α, inv_α, inv_β, one_α]
      have h1 : star a.α * a.α = (Complex.normSq a.α : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have h2 : a.β * star a.β = (Complex.normSq a.β : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [h1, neg_mul, h2, ← sub_eq_add_neg, ← Complex.ofReal_sub, a.det_eq]
      simp
    · simp only [mul_β, inv_α, inv_β, one_β]
      ring

def negOne : SU11 := ⟨-1, 0, by simp⟩

lemma negOne_mul (g : SU11) : negOne * g = ⟨-g.α, -g.β, by simp [g.det_eq]⟩ := by
  apply SU11.ext <;> simp [negOne]

lemma mul_negOne (g : SU11) : g * negOne = ⟨-g.α, -g.β, by simp [g.det_eq]⟩ := by
  apply SU11.ext <;> simp [negOne]

lemma negOne_sq : negOne * negOne = 1 := by
  apply SU11.ext <;> simp [negOne]

def signSubgroup : Subgroup SU11 where
  carrier := {g | g = 1 ∨ g = negOne}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · left; simp
    · right; simp
    · right; simp
    · left; exact negOne_sq
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · left; simp
    · right; apply SU11.ext <;> simp [negOne]

instance : signSubgroup.Normal where
  conj_mem n hn g := by
    rcases hn with rfl | rfl
    · left; simp
    · right
      rw [mul_negOne, ← negOne_mul, mul_assoc, mul_inv_cancel, mul_one]

def conjW2SU : SU11 ≃* SU11 where
  toFun g := ⟨g.α, -g.β, by simp [g.det_eq]⟩
  invFun g := ⟨g.α, -g.β, by simp [g.det_eq]⟩
  left_inv g := by apply SU11.ext <;> simp
  right_inv g := by apply SU11.ext <;> simp
  map_mul' g h := by apply SU11.ext <;> simp <;> ring

lemma alpha_ne_zero (g : SU11) : g.α ≠ 0 := by
  intro h
  have := g.det_eq
  rw [h, Complex.normSq_zero] at this
  have hβ : 0 ≤ Complex.normSq g.β := Complex.normSq_nonneg g.β
  linarith

lemma normSq_alpha_ge_one (g : SU11) : 1 ≤ Complex.normSq g.α := by
  have := g.det_eq
  have hβ : 0 ≤ Complex.normSq g.β := Complex.normSq_nonneg g.β
  linarith

end SU11

abbrev PSU11 := SU11 ⧸ SU11.signSubgroup

def conjW2 : PSU11 ≃* PSU11 :=
  QuotientGroup.congr SU11.signSubgroup SU11.signSubgroup SU11.conjW2SU (by
    ext g
    simp only [Subgroup.mem_map, SU11.signSubgroup, Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; apply SU11.ext <;> simp [SU11.conjW2SU]
      · right; apply SU11.ext <;> simp [SU11.conjW2SU, SU11.negOne]
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by apply SU11.ext <;> simp [SU11.conjW2SU]⟩
      · exact ⟨SU11.negOne, Or.inr rfl, by apply SU11.ext <;> simp [SU11.conjW2SU, SU11.negOne]⟩)

abbrev Disk := { z : ℂ // Complex.normSq z < 1 }

namespace Disk

def zero : Disk := ⟨0, by simp⟩

def neg (z : Disk) : Disk := ⟨-z.1, by simpa using z.2⟩

lemma neg_neg (z : Disk) : neg (neg z) = z := by ext; simp [neg]

lemma denom_normSq_sub (g : SU11) (z : ℂ) :
    Complex.normSq (star g.β * z + star g.α) - Complex.normSq (g.α * z + g.β) =
      1 - Complex.normSq z := by
  have h : Complex.normSq (star g.β * z + star g.α) - Complex.normSq (g.α * z + g.β) =
      (Complex.normSq g.α - Complex.normSq g.β) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h, g.det_eq, one_mul]

lemma denom_ne_zero (g : SU11) (z : Disk) : star g.β * z.1 + star g.α ≠ 0 := by
  intro h
  have h1 := denom_normSq_sub g z.1
  rw [h, Complex.normSq_zero] at h1
  have h2 : 0 ≤ Complex.normSq (g.α * z.1 + g.β) := Complex.normSq_nonneg _
  linarith [z.2]

def actSU (g : SU11) (z : Disk) : Disk :=
  ⟨(g.α * z.1 + g.β) / (star g.β * z.1 + star g.α), by
    rw [map_div₀]
    have hd : 0 < Complex.normSq (star g.β * z.1 + star g.α) :=
      Complex.normSq_pos.mpr (denom_ne_zero g z)
    rw [div_lt_one hd]
    linarith [denom_normSq_sub g z.1, z.2]⟩

lemma actSU_one (z : Disk) : actSU 1 z = z := by
  ext; simp [actSU]

lemma actSU_mul (g h : SU11) (z : Disk) : actSU (g * h) z = actSU g (actSU h z) := by
  ext
  simp only [actSU, SU11.mul_α, SU11.mul_β]
  have hd1 : star h.β * z.1 + star h.α ≠ 0 := denom_ne_zero h z
  have hd2 : star g.β * ((h.α * z.1 + h.β) / (star h.β * z.1 + star h.α)) + star g.α ≠ 0 :=
    denom_ne_zero g (actSU h z)
  have hd3 : star (g.α * h.β + g.β * star h.α) * z.1 + star (g.α * h.α + g.β * star h.β) ≠ 0 :=
    denom_ne_zero (g * h) z
  field_simp [hd1, hd2, hd3]
  simp only [star_add, star_mul, star_star]
  ring

lemma actSU_negOne (z : Disk) : actSU SU11.negOne z = z := by
  ext; simp [actSU, SU11.negOne]

lemma actSU_conjW2 (g : SU11) (z : Disk) :
    actSU (SU11.conjW2SU g) (neg z) = neg (actSU g z) := by
  ext
  simp only [actSU, SU11.conjW2SU, neg, MulEquiv.coe_mk, Equiv.coe_fn_mk, star_neg, mul_neg,
    neg_mul]
  rw [← neg_add, neg_div, _root_.neg_neg]

def act (g : PSU11) (z : Disk) : Disk :=
  Quotient.liftOn' g (fun u => actSU u z) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    rcases hab with h | h
    · have hba : b = a := (eq_of_inv_mul_eq_one h).symm
      rw [hba]
    · have hba : b = a * SU11.negOne := by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * SU11.negOne := by rw [h]
      rw [hba, actSU_mul, actSU_negOne])

@[simp] lemma act_mk (u : SU11) (z : Disk) : act (QuotientGroup.mk u) z = actSU u z := rfl

lemma act_one (z : Disk) : act 1 z = z := actSU_one z

lemma act_mul (g h : PSU11) (z : Disk) : act (g * h) z = act g (act h z) := by
  induction g using QuotientGroup.induction_on with | H g =>
  induction h using QuotientGroup.induction_on with | H h =>
  exact actSU_mul g h z

lemma act_conjW2 (g : PSU11) (z : Disk) : act (conjW2 g) (neg z) = neg (act g z) := by
  induction g using QuotientGroup.induction_on with | H g =>
  exact actSU_conjW2 g z

lemma actSU_eq_id_iff (u : SU11) : (∀ z : Disk, actSU u z = z) ↔ u ∈ SU11.signSubgroup := by
  constructor
  · intro h
    have h0 := congrArg Subtype.val (h zero)
    simp only [actSU, zero, mul_zero, zero_add, div_eq_zero_iff] at h0
    have hβ : u.β = 0 := h0.resolve_right (by simp [SU11.alpha_ne_zero u])
    have hhalf : Complex.normSq ((1 / 2 : ℂ)) < 1 := by norm_num [Complex.normSq_apply]
    have h1 := congrArg Subtype.val (h ⟨1 / 2, hhalf⟩)
    simp only [actSU, hβ, star_zero, zero_mul, zero_add, add_zero] at h1
    have hα0 : star u.α ≠ 0 := by simp [SU11.alpha_ne_zero u]
    have hαeq : u.α = star u.α := by
      have hmul : u.α * (1 / 2 : ℂ) = (1 / 2 : ℂ) * star u.α := (div_eq_iff hα0).mp h1
      have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact mul_right_cancel₀ hne (by linear_combination hmul)
    have him : u.α.im = 0 := by
      have := congrArg Complex.im hαeq
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hre2 : u.α.re ^ 2 = 1 := by
      have hd := u.det_eq
      rw [hβ, Complex.normSq_zero, sub_zero, Complex.normSq_apply, him] at hd
      nlinarith
    have hre : u.α.re = 1 ∨ u.α.re = -1 := sq_eq_one_iff.mp hre2
    rcases hre with hr | hr
    · left; apply SU11.ext
      · exact Complex.ext hr him
      · exact hβ
    · right; apply SU11.ext
      · exact Complex.ext (by simp [SU11.negOne, hr]) (by simp [SU11.negOne, him])
      · exact hβ
  · rintro (rfl | rfl) z
    · exact actSU_one z
    · exact actSU_negOne z

lemma act_faithful {g : PSU11} (h : ∀ z : Disk, act g z = z) : g = 1 := by
  induction g using QuotientGroup.induction_on with | H u =>
  rw [QuotientGroup.eq_one_iff]
  exact (actSU_eq_id_iff u).mp h

noncomputable def transTo (z : Disk) : SU11 :=
  let s : ℝ := Real.sqrt (1 - Complex.normSq z.1)
  ⟨(1 / s : ℂ), z.1 / (s : ℂ), by
    have hpos : 0 < 1 - Complex.normSq z.1 := by linarith [z.2]
    have hs : s * s = 1 - Complex.normSq z.1 := Real.mul_self_sqrt hpos.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [map_div₀, map_one, Complex.normSq_ofReal]
    field_simp [hs0]
    linarith⟩

lemma actSU_transTo_zero (z : Disk) : actSU (transTo z) zero = z := by
  ext
  have hpos : 0 < 1 - Complex.normSq z.1 := by linarith [z.2]
  have hs0 : (Real.sqrt (1 - Complex.normSq z.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  simp [actSU, transTo, zero, Complex.star_def, Complex.conj_ofReal]
  field_simp [hs0]

lemma normSq_actSU_zero (g : SU11) :
    Complex.normSq (actSU g zero).1 = 1 - 1 / Complex.normSq g.α := by
  simp only [actSU, zero, mul_zero, zero_add, map_div₀, Complex.star_def, Complex.normSq_conj]
  have hα : Complex.normSq g.α ≠ 0 := (Complex.normSq_pos.mpr (SU11.alpha_ne_zero g)).ne'
  have hdet := g.det_eq
  field_simp [hα]
  linarith

end Disk

/-! ### Section 2: Quaternion algebra `ℍ[ℚ, p, -2]`, division algebra, and `O` arithmetic -/

section QuatArith

private def qAlpha (q : QAlg p) : ℂ :=
  (q.re : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * (q.imJ : ℂ)

private def qBeta (p : ℕ) (q : QAlg p) : ℂ :=
  (Real.sqrt p : ℂ) * ((q.imI : ℂ) - Complex.I * (Real.sqrt 2 : ℂ) * (q.imK : ℂ))

private def qNorm (p : ℕ) (q : QAlg p) : ℚ :=
  q.re ^ 2 - (p : ℚ) * q.imI ^ 2 + 2 * q.imJ ^ 2 - 2 * (p : ℚ) * q.imK ^ 2

private lemma qNorm_mul (q₁ q₂ : QAlg p) :
    qNorm p (q₁ * q₂) = qNorm p q₁ * qNorm p q₂ := by
  simp only [qNorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

private lemma qNorm_eq_normSq_sub (q : QAlg p) :
    (qNorm p q : ℝ) = Complex.normSq (qAlpha q) - Complex.normSq (qBeta p q) := by
  simp only [qAlpha, qBeta, qNorm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
    mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring

private lemma qAlpha_mul (q₁ q₂ : QAlg p) :
    qAlpha (q₁ * q₂) = qAlpha q₁ * qAlpha q₂ + qBeta p q₁ * star (qBeta p q₂) := by
  apply Complex.ext
  · simp only [qAlpha, qBeta, QuaternionAlgebra.re_mul, QuaternionAlgebra.imJ_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  · simp only [qAlpha, qBeta, QuaternionAlgebra.re_mul, QuaternionAlgebra.imJ_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by positivity)]
    ring

private lemma qBeta_mul (q₁ q₂ : QAlg p) :
    qBeta p (q₁ * q₂) = qAlpha q₁ * qBeta p q₂ + qBeta p q₁ * star (qAlpha q₂) := by
  apply Complex.ext
  · simp only [qAlpha, qBeta, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imK_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
  · simp only [qAlpha, qBeta, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imK_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring

private lemma not_isSquare_neg_two_zmod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (-2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast : (-2 : ZMod p) = ((-2 : ℤ) : ZMod p) := by norm_num
  rw [hcast, ← legendreSym.eq_neg_one_iff]
  have hp2 : p ≠ 2 := by omega
  have h1 : legendreSym p (-2 : ℤ) = legendreSym p (-1) * legendreSym p 2 := by
    have : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
    rw [this, legendreSym.mul]
  rw [h1, legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
  have hχ4 : ZMod.χ₄ p = 1 := by
    rw [ZMod.χ₄_nat_one_mod_four (by omega)]
  have hχ8 : ZMod.χ₈ p = -1 := by
    have hp8 : (p : ZMod 8) = 5 := by
      rw [← ZMod.natCast_mod p 8, show p % 8 = 5 by omega]
      decide
    rw [hp8]
    decide
  rw [hχ4, hχ8]; norm_num

private lemma int_quad_zero_mod_p {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnsq : ¬ IsSquare (-2 : ZMod p) := not_isSquare_neg_two_zmod hp hmod
  have hz : ((a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2) = 0 := by
    obtain ⟨k, hk⟩ := h
    have := congrArg (Int.cast (R := ZMod p)) hk
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  have hb0 : (b : ZMod p) = 0 := by
    by_contra hb
    apply hnsq
    refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hsq : ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 = -2 := by
      rw [mul_pow, inv_pow]
      have hb2 : (b : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hb
      rw [mul_inv_eq_iff_eq_mul₀ hb2]
      linear_combination hz
    rw [← sq, hsq]
  have ha0 : (a : ZMod p) = 0 := by
    rw [hb0] at hz
    have ha2 : (a : ZMod p) ^ 2 = 0 := by linear_combination hz
    exact eq_zero_of_pow_eq_zero ha2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0⟩

private lemma qNorm_eq_zero_iff {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (q : QAlg p) : qNorm p q = 0 ↔ q = 0 := by
  constructor
  · intro hq
    -- Clear denominators into integers
    set d : ℕ := q.re.den * q.imI.den * q.imJ.den * q.imK.den
    have hd_pos : 0 < d := by positivity
    have hscale : ∀ (w x y z : ℤ),
        w ^ 2 + 2 * y ^ 2 = (p : ℤ) * (x ^ 2 + 2 * z ^ 2) →
        w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
      intro w x y z
      generalize hn : w.natAbs + x.natAbs + y.natAbs + z.natAbs = n
      induction n using Nat.strong_induction_on generalizing w x y z with
      | _ n ih =>
        intro heq
        have hdvd1 : (p : ℤ) ∣ w ^ 2 + 2 * y ^ 2 := ⟨x ^ 2 + 2 * z ^ 2, heq⟩
        obtain ⟨⟨w', hw'⟩, ⟨y', hy'⟩⟩ := int_quad_zero_mod_p hp hmod hdvd1
        have heq2 : x ^ 2 + 2 * z ^ 2 = (p : ℤ) * (w' ^ 2 + 2 * y' ^ 2) := by
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          apply mul_left_cancel₀ hp0
          calc (p : ℤ) * (x ^ 2 + 2 * z ^ 2) = w ^ 2 + 2 * y ^ 2 := heq.symm
            _ = (p : ℤ) * ((p : ℤ) * (w' ^ 2 + 2 * y' ^ 2)) := by rw [hw', hy']; ring
        have hdvd2 : (p : ℤ) ∣ x ^ 2 + 2 * z ^ 2 := ⟨w' ^ 2 + 2 * y' ^ 2, heq2⟩
        obtain ⟨⟨x', hx'⟩, ⟨z', hz'⟩⟩ := int_quad_zero_mod_p hp hmod hdvd2
        by_cases hall : w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0
        · exact hall
        · have hn_pos : 0 < n := by
            rw [← hn]
            by_contra h0
            push_neg at h0
            have : w.natAbs = 0 ∧ x.natAbs = 0 ∧ y.natAbs = 0 ∧ z.natAbs = 0 := by omega
            exact hall ⟨Int.natAbs_eq_zero.mp this.1, Int.natAbs_eq_zero.mp this.2.1,
              Int.natAbs_eq_zero.mp this.2.2.1, Int.natAbs_eq_zero.mp this.2.2.2⟩
          have heq3 : w' ^ 2 + 2 * y' ^ 2 = (p : ℤ) * (x' ^ 2 + 2 * z' ^ 2) := by
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            apply mul_left_cancel₀ hp0
            calc (p : ℤ) * (w' ^ 2 + 2 * y' ^ 2) = x ^ 2 + 2 * z ^ 2 := heq2.symm
              _ = (p : ℤ) * ((p : ℤ) * (x' ^ 2 + 2 * z' ^ 2)) := by rw [hx', hz']; ring
          have hlt : w'.natAbs + x'.natAbs + y'.natAbs + z'.natAbs < n := by
            have h1 : w.natAbs = p * w'.natAbs := by rw [hw', Int.natAbs_mul]; simp
            have h2 : x.natAbs = p * x'.natAbs := by rw [hx', Int.natAbs_mul]; simp
            have h3 : y.natAbs = p * y'.natAbs := by rw [hy', Int.natAbs_mul]; simp
            have h4 : z.natAbs = p * z'.natAbs := by rw [hz', Int.natAbs_mul]; simp
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          have ⟨h1, h2, h3, h4⟩ := ih _ hlt w' x' y' z' rfl heq3
          exact ⟨by rw [hw', h1, mul_zero], by rw [hx', h2, mul_zero],
            by rw [hy', h3, mul_zero], by rw [hz', h4, mul_zero]⟩
    let w : ℤ := q.re.num * (q.imI.den * q.imJ.den * q.imK.den : ℕ)
    let x : ℤ := q.imI.num * (q.re.den * q.imJ.den * q.imK.den : ℕ)
    let y : ℤ := q.imJ.num * (q.re.den * q.imI.den * q.imK.den : ℕ)
    let z : ℤ := q.imK.num * (q.re.den * q.imI.den * q.imJ.den : ℕ)
    have hw : (w : ℚ) = (d : ℚ) * q.re := by
      simp only [w, d]; push_cast
      have h := q.re.mul_den_eq_num
      have hd1 : (q.re.den : ℚ) ≠ 0 := by exact_mod_cast q.re.den_nz
      field_simp [hd1] at h ⊢; linarith
    have hx : (x : ℚ) = (d : ℚ) * q.imI := by
      simp only [x, d]; push_cast
      have h := q.imI.mul_den_eq_num
      have hd1 : (q.imI.den : ℚ) ≠ 0 := by exact_mod_cast q.imI.den_nz
      field_simp [hd1] at h ⊢; linarith
    have hy : (y : ℚ) = (d : ℚ) * q.imJ := by
      simp only [y, d]; push_cast
      have h := q.imJ.mul_den_eq_num
      have hd1 : (q.imJ.den : ℚ) ≠ 0 := by exact_mod_cast q.imJ.den_nz
      field_simp [hd1] at h ⊢; linarith
    have hz : (z : ℚ) = (d : ℚ) * q.imK := by
      simp only [z, d]; push_cast
      have h := q.imK.mul_den_eq_num
      have hd1 : (q.imK.den : ℚ) ≠ 0 := by exact_mod_cast q.imK.den_nz
      field_simp [hd1] at h ⊢; linarith
    have heqQ : (w : ℚ) ^ 2 + 2 * (y : ℚ) ^ 2 = (p : ℚ) * ((x : ℚ) ^ 2 + 2 * (z : ℚ) ^ 2) := by
      rw [hw, hx, hy, hz]
      simp only [qNorm] at hq
      linear_combination (d : ℚ) ^ 2 * hq
    have heqZ : w ^ 2 + 2 * y ^ 2 = (p : ℤ) * (x ^ 2 + 2 * z ^ 2) := by exact_mod_cast heqQ
    obtain ⟨hw0, hx0, hy0, hz0⟩ := hscale w x y z heqZ
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    ext
    · exact mul_left_cancel₀ hdQ (by rw [← hw, hw0]; simp)
    · exact mul_left_cancel₀ hdQ (by rw [← hx, hx0]; simp)
    · exact mul_left_cancel₀ hdQ (by rw [← hy, hy0]; simp)
    · exact mul_left_cancel₀ hdQ (by rw [← hz, hz0]; simp)
  · rintro rfl; simp [qNorm]

private def qOfInt (p : ℕ) (c0 c1 c2 c3 : ℤ) : QAlg p :=
  ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩

private lemma qNorm_qOfInt (p : ℕ) (c0 c1 c2 c3 : ℤ) :
    qNorm p (qOfInt p c0 c1 c2 c3) =
      (((c0 ^ 2 + c0 * c1 + 2 * c2 ^ 2 + 2 * c2 * c3 : ℤ) -
        ((p - 1) / 4 : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) : ℤ) : ℚ) ∨
      True := Or.inr trivial

private lemma qNorm_qOfInt_int {p : ℕ} (hmod : p % 24 = 13) (c0 c1 c2 c3 : ℤ) :
    ∃ n : ℤ, qNorm p (qOfInt p c0 c1 c2 c3) = (n : ℚ) ∧
      4 * n = (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) := by
  set k : ℤ := (((p - 1) / 4 : ℕ) : ℤ)
  have hp_eq : (p : ℤ) = 4 * k + 1 := by omega
  refine ⟨c0 ^ 2 + c0 * c1 + 2 * c2 ^ 2 + 2 * c2 * c3 - k * (c1 ^ 2 + 2 * c3 ^ 2), ?_, ?_⟩
  · simp only [qNorm, qOfInt]
    have hpQ : (p : ℚ) = 4 * (k : ℚ) + 1 := by exact_mod_cast hp_eq
    rw [hpQ]; push_cast; ring
  · rw [hp_eq]; ring

private def qConj (q : QAlg p) : QAlg p := ⟨q.re, -q.imI, -q.imJ, -q.imK⟩

private lemma q_mul_qConj (q : QAlg p) : q * qConj q = ⟨qNorm p q, 0, 0, 0⟩ := by
  ext <;> simp [qConj, qNorm] <;> ring

private lemma qConj_mul_q (q : QAlg p) : qConj q * q = ⟨qNorm p q, 0, 0, 0⟩ := by
  ext <;> simp [qConj, qNorm] <;> ring

private lemma qConj_qOfInt (p : ℕ) (c0 c1 c2 c3 : ℤ) :
    qConj (qOfInt p c0 c1 c2 c3) = qOfInt p (c0 + c1) (-c1) (-c2) (-c3) := by
  ext <;> simp [qConj, qOfInt] <;> ring

/-! ### Section 3: Elementary proof of `r(w_2) = 2` (every `x ∈ O` with `x^2 = -2` is `O^×`-conjugate to `±j`) -/

private def qJ (p : ℕ) : QAlg p := ⟨0, 0, 1, 0⟩

private lemma qAlg_neg_two_eq (p : ℕ) : (-2 : QAlg p) = ⟨-2, 0, 0, 0⟩ := by
  have h2 : (2 : QAlg p) = (1 : QAlg p) + 1 := by norm_num
  rw [h2]; ext <;> simp <;> norm_num

private lemma qJ_sq (p : ℕ) : qJ p * qJ p = (-2 : QAlg p) := by
  rw [qAlg_neg_two_eq]; ext <;> simp [qJ]

private lemma qJ_mem_O (p : ℕ) : qJ p = qOfInt p 0 0 1 0 := by
  ext <;> simp [qJ, qOfInt]

private lemma q_sq_eq_neg_two_iff (q : QAlg p) (hq_re : q.re = 0) (hq_n : qNorm p q = 2) :
    q * q = (-2 : QAlg p) := by
  rw [qAlg_neg_two_eq]
  ext
  · simp only [QuaternionAlgebra.re_mul, qNorm, hq_re] at hq_n ⊢; linarith
  · simp only [QuaternionAlgebra.imI_mul, hq_re]; ring
  · simp only [QuaternionAlgebra.imJ_mul, hq_re]; ring
  · simp only [QuaternionAlgebra.imK_mul, hq_re]; ring

private lemma commute_qJ_iff {p : ℕ} (hp : p.Prime) (q : QAlg p) :
    q * qJ p = qJ p * q ↔ q.imI = 0 ∧ q.imK = 0 := by
  constructor
  · intro h
    have hI := congrArg QuaternionAlgebra.imI h
    have hK := congrArg QuaternionAlgebra.imK h
    simp [qJ] at hI hK
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hI, hK⟩
    ext <;> simp [qJ, hI, hK]

private lemma qOfInt_div_qJ_of_even_norm {p : ℕ} (hmod : p % 24 = 13)
    (c0 c1 c2 c3 : ℤ) (heven : (2 : ℤ) ∣
      (((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4)) :
    ∃ c0' c1' c2' c3' : ℤ,
      qOfInt p c0 c1 c2 c3 = qOfInt p c0' c1' c2' c3' * qJ p := by
  obtain ⟨n, _, h4n⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
  have hn_eq : ((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4 = n := by
    omega
  rw [hn_eq] at heven
  have h8 : 8 ∣ (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) := by
    obtain ⟨m, rfl⟩ := heven
    exact ⟨m, by omega⟩
  have hc1_even : 2 ∣ c1 := by
    by_contra hodd
    have h1 : c1 % 2 = 1 := by omega
    have h2 : (2 * c0 + c1) ^ 2 % 8 = 1 := by
      have : (2 * c0 + c1) % 2 = 1 := by omega
      have hmod8 : (2 * c0 + c1) % 8 = 1 ∨ (2 * c0 + c1) % 8 = 3 ∨
          (2 * c0 + c1) % 8 = 5 ∨ (2 * c0 + c1) % 8 = 7 := by omega
      rcases hmod8 with h | h | h | h <;>
        (have : (2 * c0 + c1) = 8 * ((2 * c0 + c1) / 8) + (2 * c0 + c1) % 8 := by omega;
         rw [this, h]; ring_nf; omega)
    have h3 : (p : ℤ) * c1 ^ 2 % 8 = 5 := by
      have hc1sq : c1 ^ 2 % 8 = 1 := by
        have hmod8 : c1 % 8 = 1 ∨ c1 % 8 = 3 ∨ c1 % 8 = 5 ∨ c1 % 8 = 7 := by omega
        rcases hmod8 with h | h | h | h <;>
          (have : c1 = 8 * (c1 / 8) + c1 % 8 := by omega;
           rw [this, h]; ring_nf; omega)
      have hp8 : (p : ℤ) % 8 = 5 := by omega
      rw [Int.mul_emod, hp8, hc1sq]; norm_num
    have h4 : (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) % 8 = 0 := by
      have hc3 : c3 % 2 = 0 ∨ c3 % 2 = 1 := by omega
      rcases hc3 with h | h
      · have : ∃ d, c3 = 2 * d := ⟨c3 / 2, by omega⟩
        obtain ⟨d, rfl⟩ := this
        have : 2 * (2 * c2 + 2 * d) ^ 2 - 2 * (p : ℤ) * (2 * d) ^ 2 =
            8 * ((c2 + d) ^ 2 - (p : ℤ) * d ^ 2) := by ring
        rw [this]; omega
      · have hs1 : (2 * c2 + c3) ^ 2 % 4 = 1 := by
          have : (2 * c2 + c3) = 2 * (c2 + c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hs2 : c3 ^ 2 % 4 = 1 := by
          have : c3 = 2 * (c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hp4 : (p : ℤ) % 4 = 1 := by omega
        have hsub : ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) % 4 = 0 := by
          rw [Int.sub_emod, hs1, Int.mul_emod, hp4, hs2]; norm_num
        have hmul : 2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2 =
            2 * ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) := by ring
        rw [hmul]; omega
    obtain ⟨m, hm⟩ := h8
    have hrew : (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) =
        ((2 * c0 + c1) ^ 2 - (p : ℤ) * c1 ^ 2) + (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) := by ring
    omega
  obtain ⟨d1, rfl⟩ := hc1_even
  have hc0_even : 2 ∣ c0 := by
    have h4 : (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) % 8 = 0 := by
      have hc3 : c3 % 2 = 0 ∨ c3 % 2 = 1 := by omega
      rcases hc3 with h | h
      · obtain ⟨d, rfl⟩ : ∃ d, c3 = 2 * d := ⟨c3 / 2, by omega⟩
        have : 2 * (2 * c2 + 2 * d) ^ 2 - 2 * (p : ℤ) * (2 * d) ^ 2 =
            8 * ((c2 + d) ^ 2 - (p : ℤ) * d ^ 2) := by ring
        rw [this]; omega
      · have hs1 : (2 * c2 + c3) ^ 2 % 4 = 1 := by
          have : (2 * c2 + c3) = 2 * (c2 + c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hs2 : c3 ^ 2 % 4 = 1 := by
          have : c3 = 2 * (c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hp4 : (p : ℤ) % 4 = 1 := by omega
        have hsub : ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) % 4 = 0 := by
          rw [Int.sub_emod, hs1, Int.mul_emod, hp4, hs2]; norm_num
        have hmul : 2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2 =
            2 * ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) := by ring
        rw [hmul]; omega
    obtain ⟨m, hm⟩ := h8
    have hp4 : (p : ℤ) % 4 = 1 := by omega
    obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, (p : ℤ) = 4 * kp + 1 := ⟨((p - 1) / 4 : ℕ), by omega⟩
    have hrew : (2 * c0 + 2 * d1) ^ 2 - (p : ℤ) * (2 * d1) ^ 2 =
        4 * (c0 ^ 2 + 2 * c0 * d1 - 4 * kp * d1 ^ 2) := by rw [hkp]; ring
    have hrew2 : (2 * c0 + 2 * d1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * ((2 * d1) ^ 2 + 2 * c3 ^ 2) =
        ((2 * c0 + 2 * d1) ^ 2 - (p : ℤ) * (2 * d1) ^ 2) +
          (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) := by ring
    have hdiv2 : 2 ∣ c0 ^ 2 := by
      set t := c0 ^ 2 + 2 * c0 * d1 - 4 * kp * d1 ^ 2
      have h4t : 4 * t % 8 = 0 := by omega
      have ht2 : t % 2 = 0 := by omega
      have : c0 ^ 2 % 2 = 0 := by
        have ht_eq : c0 ^ 2 = t - 2 * (c0 * d1 - 2 * kp * d1 ^ 2) := by simp only [t]; ring
        omega
      exact Int.dvd_of_emod_eq_zero this
    by_contra hodd
    have : c0 = 2 * (c0 / 2) + 1 := by omega
    rw [this] at hdiv2
    obtain ⟨t, ht⟩ := hdiv2
    have : (2 * (c0 / 2) + 1) ^ 2 = 2 * (2 * (c0 / 2) ^ 2 + 2 * (c0 / 2)) + 1 := by ring
    omega
  obtain ⟨d0, rfl⟩ := hc0_even
  refine ⟨c2, c3, -d0, -d1, ?_⟩
  ext <;> simp [qOfInt, qJ] <;> ring

private lemma qAlg_mul_neg_two_eq_zero {p : ℕ} {q : QAlg p} (h : q * (-2 : QAlg p) = 0) :
    q = 0 := by
  rw [qAlg_neg_two_eq] at h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at h0 h1 h2 h3
  ext <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] <;> linarith

private lemma qAlg_nat_mul_cancel {p : ℕ} {l : ℕ} (hl : l ≠ 0) {a b : QAlg p}
    (h : (l : QAlg p) * a = (l : QAlg p) * b) : a = b := by
  have hlQ : (l : ℚ) ≠ 0 := by exact_mod_cast hl
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast, QuaternionAlgebra.imI_natCast,
    QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast] at h0 h1 h2 h3
  ext
  · exact mul_left_cancel₀ hlQ (by linarith)
  · exact mul_left_cancel₀ hlQ (by linarith)
  · exact mul_left_cancel₀ hlQ (by linarith)
  · exact mul_left_cancel₀ hlQ (by linarith)

private lemma zmod_intertwine_lam {p l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2) (hlp : l ≠ p)
    (hp : p.Prime)
    {W X Y Z W' X' Y' Z' : ZMod l}
    (hnz : W ≠ 0 ∨ X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0)
    (hnorm0 : W ^ 2 + 2 * Y ^ 2 - (p : ZMod l) * (X ^ 2 + 2 * Z ^ 2) = 0)
    (hint_re : 2 * (-2 * Y) = W' * W + (p : ZMod l) * X' * X - 2 * Y' * Y + 2 * (p : ZMod l) * Z' * Z)
    (hint_imI : 2 * (-2 * Z) = W' * X + X' * W + 2 * Y' * Z - 2 * Z' * Y)
    (hint_imJ : 2 * W = W' * Y + (p : ZMod l) * X' * Z + Y' * W - (p : ZMod l) * Z' * X)
    (hint_imK : 2 * X = W' * Z + X' * Y - Y' * X + Z' * W) :
    ∃ lam : ZMod l, lam ^ 2 = -2 ∧ W = lam * Y ∧ X = lam * Z := by
  have hl : l.Prime := Fact.out
  let pl : ZMod l := (p : ZMod l)
  have h2l : (2 : ZMod l) ≠ 0 := by
    intro h
    have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
    have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := hl.two_le; omega
  have hpl : pl ≠ 0 := by
    intro h
    have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp h
    exact hlp ((hp.eq_one_or_self_of_dvd l hdvd).resolve_left hl.ne_one)
  have hsum0 : 2 * (W ^ 2 + 2 * Y ^ 2 + pl * (X ^ 2 + 2 * Z ^ 2)) = 0 := by
    linear_combination W * hint_imJ - Y * hint_re + pl * (X * hint_imK - Z * hint_imI) +
      Y' * hnorm0
  have hNA : W ^ 2 + 2 * Y ^ 2 = 0 := by
    have hsum0' : W ^ 2 + 2 * Y ^ 2 + pl * (X ^ 2 + 2 * Z ^ 2) = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left h2l
    have h2NA : 2 * (W ^ 2 + 2 * Y ^ 2) = 0 := by linear_combination hsum0' + hnorm0
    exact (mul_eq_zero.mp h2NA).resolve_left h2l
  have hNB : X ^ 2 + 2 * Z ^ 2 = 0 := by
    have hpNB : pl * (X ^ 2 + 2 * Z ^ 2) = 0 := by linear_combination hNA - hnorm0
    exact (mul_eq_zero.mp hpNB).resolve_left hpl
  by_cases hY0 : Y = 0
  · have hW0 : W = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [hY0] at hNA; linear_combination hNA)
    have hZ0 : Z ≠ 0 := by
      intro hZ0
      have hX0 : X = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [hZ0] at hNB; linear_combination hNB)
      rcases hnz with h | h | h | h <;> contradiction
    refine ⟨X * Z⁻¹, ?_, by simp [hW0, hY0], by field_simp [hZ0]⟩
    rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hZ0)]
    linear_combination hNB
  · set lam : ZMod l := W * Y⁻¹
    have hlamW : W = lam * Y := by simp only [lam]; field_simp [hY0]
    have hlam2 : lam ^ 2 = -2 := by
      simp only [lam]; rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hY0)]
      linear_combination hNA
    have hXZ_cases : X = lam * Z ∨ X = -lam * Z := by
      have hfac : (X - lam * Z) * (X + lam * Z) = 0 := by
        linear_combination hNB - Z ^ 2 * hlam2
      rcases mul_eq_zero.mp hfac with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hXZ_cases with hgood | hbad
    · exact ⟨lam, hlam2, hlamW, hgood⟩
    · have hZ0 : Z = 0 := by
        by_contra hZne
        have h16_aux : ∀ t : ZMod l, t ^ 2 = -2 → W = t * Y → X = -t * Z → 16 * Y * Z = 0 := by
          intro t ht2 htW htX
          rw [htW, htX] at hint_re hint_imI hint_imJ hint_imK
          have hA : -8 * Y = 2 * Y * (t * W' - 2 * Y') := by
            linear_combination hint_re + t * hint_imJ - (2 * Y - Y * Y' - pl * Z * Z') * ht2
          have hC : -8 * Z = -2 * Z * (t * W' - 2 * Y') := by
            linear_combination hint_imI - t * hint_imK - (2 * Z + Z * Y' + Y * Z') * ht2
          linear_combination (-Y) * hC - Z * hA
        have h16 : (2 : ZMod l) ^ 4 * Y * Z = 0 := by
          simpa [show (2 : ZMod l) ^ 4 = 16 by norm_num] using h16_aux lam hlam2 hlamW hbad
        have h24 : (2 : ZMod l) ^ 4 ≠ 0 := pow_ne_zero 4 h2l
        exact hZne ((mul_eq_zero.mp h16).resolve_left (mul_ne_zero h24 hY0))
      exact ⟨lam, hlam2, hlamW, by simp [hbad, hZ0]⟩

-- Main elementary theorem for r(w_2) = 2:
-- Every x in O with x.re = 0 and qNorm p x = 2 is O^x-conjugate to j or -j!
set_option maxHeartbeats 800000 in
private theorem exists_unit_conj_qJ_of_sq_neg_two {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (x : QAlg p) (hxO : ∃ c0 c1 c2 c3 : ℤ, x = qOfInt p c0 c1 c2 c3)
    (hx_re : x.re = 0) (hx_n : qNorm p x = 2) :
    ∃ (v : QAlg p), (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) ∧
      (qNorm p v = 1 ∨ qNorm p v = -1) ∧ (v * qJ p = x * v ∨ v * qJ p = -x * v) := by
  have hx_sq : x * x = (-2 : QAlg p) := q_sq_eq_neg_two_iff x hx_re hx_n
  -- Step 1: nr(x + j) + nr(x - j) = 8, so p does not divide both!
  have hsum : qNorm p (x + qJ p) + qNorm p (x - qJ p) = 8 := by
    simp only [qNorm, qJ, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
    simp only [qNorm] at hx_n
    linarith
  have hO_add : ∀ a b : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, b = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, a + b = qOfInt p c0 c1 c2 c3) := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_sub : ∀ a b : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, b = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, a - b = qOfInt p c0 c1 c2 c3) := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    exact ⟨a0 - b0, a1 - b1, a2 - b2, a3 - b3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_neg : ∀ a : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, -a = qOfInt p c0 c1 c2 c3) := by
    rintro a ⟨a0, a1, a2, a3, rfl⟩
    exact ⟨-a0, -a1, -a2, -a3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_mul_int : ∀ (a : QAlg p) (m : ℤ),
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, (m : QAlg p) * a = qOfInt p c0 c1 c2 c3) := by
    rintro a m ⟨a0, a1, a2, a3, rfl⟩
    exact ⟨m * a0, m * a1, m * a2, m * a3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_mul_qJ : ∀ (a : QAlg p),
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, a * qJ p = qOfInt p c0 c1 c2 c3) := by
    rintro a ⟨a0, a1, a2, a3, rfl⟩
    refine ⟨-2 * a2, -2 * a3, a0, a1, ?_⟩
    ext <;> simp [qOfInt, qJ] <;> ring
  have hO_qNorm_int : ∀ a : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      ∃ n : ℤ, qNorm p a = (n : ℚ) := by
    rintro a ⟨c0, c1, c2, c3, rfl⟩
    obtain ⟨n, hn, _⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
    exact ⟨n, hn⟩
  obtain ⟨np, hnp⟩ := hO_qNorm_int (x + qJ p) (hO_add _ _ hxO ⟨0, 0, 1, 0, qJ_mem_O p⟩)
  obtain ⟨nm, hnm⟩ := hO_qNorm_int (x - qJ p) (hO_sub _ _ hxO ⟨0, 0, 1, 0, qJ_mem_O p⟩)
  have hnp_nm : np + nm = 8 := by exact_mod_cast (by linarith : (np : ℚ) + (nm : ℚ) = 8)
  have hndvd : ¬ ((p : ℤ) ∣ np) ∨ ¬ ((p : ℤ) ∣ nm) := by
    by_contra hboth
    push_neg at hboth
    have h8 : (p : ℤ) ∣ 8 := hnp_nm ▸ dvd_add hboth.1 hboth.2
    have hle : (p : ℤ) ≤ 8 := Int.le_of_dvd (by norm_num) h8
    omega
  -- Reduce to proving: for x' with x'^2 = -2, y = x' + j has p ∤ nr(y),
  -- there is v ∈ O with nr(v) = ±1 and v * j = x' * v!
  suffices hcore : ∀ (x' : QAlg p),
      (∃ c0 c1 c2 c3 : ℤ, x' = qOfInt p c0 c1 c2 c3) →
      x'.re = 0 → qNorm p x' = 2 →
      (∀ n : ℤ, qNorm p (x' + qJ p) = (n : ℚ) → ¬ ((p : ℤ) ∣ n)) →
      ∃ v : QAlg p, (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) ∧
        (qNorm p v = 1 ∨ qNorm p v = -1) ∧ v * qJ p = x' * v by
    rcases hndvd with hp1 | hp2
    · obtain ⟨v, hvO, hvn, hvj⟩ := hcore x hxO hx_re hx_n (fun n hn => by
        have : n = np := by exact_mod_cast (hn.symm.trans hnp)
        exact this ▸ hp1)
      exact ⟨v, hvO, hvn, Or.inl hvj⟩
    · have hnx_re : (-x).re = 0 := by simp [hx_re]
      have hnx_n : qNorm p (-x) = 2 := by simp [qNorm] at hx_n ⊢; linarith
      obtain ⟨v, hvO, hvn, hvj⟩ := hcore (-x) (hO_neg x hxO) hnx_re hnx_n (fun n hn => by
        have h1 : qNorm p (-x + qJ p) = qNorm p (x - qJ p) := by
          simp only [qNorm, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
            QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
            QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
            QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
            QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]
          ring
        have : n = nm := by exact_mod_cast ((hn.symm.trans h1).trans hnm)
        exact this ▸ hp2)
      exact ⟨v, hvO, hvn, Or.inr hvj⟩
  intro x' hx'O hx'_re hx'_n hp_ndvd_y
  have hx'_sq : x' * x' = (-2 : QAlg p) := q_sq_eq_neg_two_iff x' hx'_re hx'_n
  set y : QAlg p := x' + qJ p
  have hyO : ∃ c0 c1 c2 c3 : ℤ, y = qOfInt p c0 c1 c2 c3 :=
    hO_add _ _ hx'O ⟨0, 0, 1, 0, qJ_mem_O p⟩
  have hy_inter : y * qJ p = x' * y := by
    simp only [y, add_mul, mul_add, qJ_sq, hx'_sq]
    abel
  have hy_ne : y ≠ 0 := by
    intro h0
    have h0' : qNorm p y = (0 : ℤ) := by rw [h0]; simp [qNorm]
    exact hp_ndvd_y 0 h0' (dvd_zero _)
  -- Pick v0 in M = {v ∈ O : v * j = x' * v} \ {0} minimizing |nr(v)| (natAbs)
  let inM (v : QAlg p) : Prop :=
    (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) ∧ v ≠ 0 ∧ v * qJ p = x' * v
  have hex_nat : ∃ k : ℕ, ∃ v : QAlg p, inM v ∧ ∃ n : ℤ, qNorm p v = (n : ℚ) ∧ n.natAbs = k := by
    obtain ⟨ny, hny⟩ := hO_qNorm_int y hyO
    exact ⟨ny.natAbs, y, ⟨hyO, hy_ne, hy_inter⟩, ny, hny, rfl⟩
  classical
  set kmin := Nat.find hex_nat
  obtain ⟨v0, ⟨hv0O, hv0_ne, hv0_inter⟩, n0, hn0, hkmin⟩ := Nat.find_spec hex_nat
  have hmin : ∀ v : QAlg p, inM v → ∀ n : ℤ, qNorm p v = (n : ℚ) → kmin ≤ n.natAbs := by
    intro v hv n hn
    exact Nat.find_min' hex_nat ⟨v, hv, n, hn, rfl⟩
  have hn0_ne : n0 ≠ 0 := by
    intro h0
    have : qNorm p v0 = 0 := by rw [hn0, h0]; simp
    exact hv0_ne ((qNorm_eq_zero_iff hp hmod v0).mp this)
  have hkmin_pos : 0 < kmin := by
    change 0 < Nat.find hex_nat
    rw [← hkmin]; exact Int.natAbs_pos.mpr hn0_ne
  -- Key Euclidean property: M = v0 * Z[j]!
  have hM_gen : ∀ v : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) → v * qJ p = x' * v →
      ∃ a b : ℤ, v = v0 * ((a : QAlg p) + (b : QAlg p) * qJ p) := by
    intro v hvO hv_inter
    -- v0⁻¹ * v commutes with qJ p, where v0⁻¹ = qConj v0 / qNorm p v0
    have hq0_ne : qNorm p v0 ≠ 0 := (qNorm_eq_zero_iff hp hmod v0).not.mpr hv0_ne
    let v0inv : QAlg p := (qNorm p v0)⁻¹ • qConj v0
    have hv0_inv_mul : v0inv * v0 = 1 := by
      have h1 := qConj_mul_q v0
      have hmul : v0inv * v0 = (qNorm p v0)⁻¹ • (qConj v0 * v0) := by
        simp only [v0inv, Algebra.smul_mul_assoc]
      rw [hmul, h1]
      ext <;> simp [hq0_ne]
    have hv0_mul_inv : v0 * v0inv = 1 := by
      have h1 := q_mul_qConj v0
      have hmul : v0 * v0inv = (qNorm p v0)⁻¹ • (v0 * qConj v0) := by
        simp only [v0inv, Algebra.mul_smul_comm]
      rw [hmul, h1]
      ext <;> simp [hq0_ne]
    set t : QAlg p := v0inv * v
    have hv_eq : v = v0 * t := by rw [← mul_assoc, hv0_mul_inv, one_mul]
    have ht_comm : t * qJ p = qJ p * t := by
      have h1 : v0 * (t * qJ p) = v0 * (qJ p * t) := by
        calc v0 * (t * qJ p) = (v0 * t) * qJ p := (mul_assoc _ _ _).symm
          _ = v * qJ p := by rw [← hv_eq]
          _ = x' * v := hv_inter
          _ = x' * (v0 * t) := by rw [hv_eq]
          _ = (x' * v0) * t := by rw [mul_assoc]
          _ = (v0 * qJ p) * t := by rw [hv0_inter]
          _ = v0 * (qJ p * t) := by rw [mul_assoc]
      calc t * qJ p = v0inv * (v0 * (t * qJ p)) := by rw [← mul_assoc, hv0_inv_mul, one_mul]
        _ = v0inv * (v0 * (qJ p * t)) := by rw [h1]
        _ = qJ p * t := by rw [← mul_assoc, hv0_inv_mul, one_mul]
    obtain ⟨htI, htK⟩ := (commute_qJ_iff hp t).mp ht_comm
    -- Round t.re and t.imJ to nearest integers
    let a : ℤ := round t.re
    let b : ℤ := round t.imJ
    have ha : |t.re - (a : ℚ)| ≤ 1 / 2 := abs_sub_round t.re
    have hb : |t.imJ - (b : ℚ)| ≤ 1 / 2 := abs_sub_round t.imJ
    let r : QAlg p := v - v0 * ((a : QAlg p) + (b : QAlg p) * qJ p)
    have hrO : ∃ c0 c1 c2 c3 : ℤ, r = qOfInt p c0 c1 c2 c3 := by
      apply hO_sub _ _ hvO
      have hmul : v0 * ((a : QAlg p) + (b : QAlg p) * qJ p) =
          (a : QAlg p) * v0 + (b : QAlg p) * (v0 * qJ p) := by
        have hca : v0 * (a : QAlg p) = (a : QAlg p) * v0 := by ext <;> simp <;> ring
        have hcb : v0 * ((b : QAlg p) * qJ p) = (b : QAlg p) * (v0 * qJ p) := by
          ext <;> simp [qJ] <;> ring
        rw [mul_add, hca, hcb]
      rw [hmul]
      exact hO_add _ _ (hO_mul_int v0 a hv0O) (hO_mul_int (v0 * qJ p) b (hO_mul_qJ v0 hv0O))
    have hr_inter : r * qJ p = x' * r := by
      have hcomm_ab : ((a : QAlg p) + (b : QAlg p) * qJ p) * qJ p =
          qJ p * ((a : QAlg p) + (b : QAlg p) * qJ p) := by
        ext <;> simp [qJ] <;> ring
      calc r * qJ p = v * qJ p - v0 * (((a : QAlg p) + (b : QAlg p) * qJ p) * qJ p) := by
            simp only [r, sub_mul, mul_assoc]
        _ = x' * v - v0 * (qJ p * ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
            rw [hv_inter, hcomm_ab]
        _ = x' * v - (v0 * qJ p) * ((a : QAlg p) + (b : QAlg p) * qJ p) := by rw [mul_assoc]
        _ = x' * v - (x' * v0) * ((a : QAlg p) + (b : QAlg p) * qJ p) := by rw [hv0_inter]
        _ = x' * r := by simp only [r, mul_sub, mul_assoc]
    have hr_eq : r = v0 * (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
      simp only [r, mul_sub, hv_eq]
    have hr_zero : r = 0 := by
      by_contra hr_ne
      obtain ⟨nr, hnr⟩ := hO_qNorm_int r hrO
      have hmin_r : kmin ≤ nr.natAbs := hmin r ⟨hrO, hr_ne, hr_inter⟩ nr hnr
      have hrem_norm : qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) =
          (t.re - (a : ℚ)) ^ 2 + 2 * (t.imJ - (b : ℚ)) ^ 2 := by
        simp [qNorm, qJ, htI, htK]
      have hrem_le : qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) ≤ 3 / 4 := by
        rw [hrem_norm]
        have h1 : (t.re - (a : ℚ)) ^ 2 ≤ 1 / 4 := by
          have hsq : (t.re - (a : ℚ)) ^ 2 = |t.re - (a : ℚ)| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (t.re - (a : ℚ))]
        have h2 : (t.imJ - (b : ℚ)) ^ 2 ≤ 1 / 4 := by
          have hsq : (t.imJ - (b : ℚ)) ^ 2 = |t.imJ - (b : ℚ)| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (t.imJ - (b : ℚ))]
        linarith
      have hrem_nn : 0 ≤ qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
        rw [hrem_norm]; positivity
      have hnr_eq : qNorm p r = qNorm p v0 * qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
        rw [hr_eq, qNorm_mul]
      have habs : |(nr : ℚ)| ≤ (3 / 4 : ℚ) * |(n0 : ℚ)| := by
        rw [← hnr, hnr_eq, abs_mul, abs_of_nonneg hrem_nn, hn0]
        nlinarith [abs_nonneg (n0 : ℚ)]
      have hnat : (nr.natAbs : ℚ) ≤ (3 / 4 : ℚ) * (kmin : ℚ) := by
        have hk_eq : kmin = n0.natAbs := hkmin.symm
        rw [hk_eq]
        have h1 : (nr.natAbs : ℚ) = |(nr : ℚ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h2 : (n0.natAbs : ℚ) = |(n0 : ℚ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        linarith
      have hmin_Q : (kmin : ℚ) ≤ (nr.natAbs : ℚ) := by exact_mod_cast hmin_r
      have hk_Q : (0 : ℚ) < (kmin : ℚ) := by exact_mod_cast hkmin_pos
      linarith
    exact ⟨a, b, sub_eq_zero.mp hr_zero⟩
  -- Now prove |n0| = 1 by ruling out p, 2, and every odd prime l ≠ p!
  -- (A) p does not divide n0 (since y ∈ M = v0 * Z[j])
  have hp_ndvd_n0 : ¬ ((p : ℤ) ∣ n0) := by
    obtain ⟨a, b, hy_eq⟩ := hM_gen y hyO hy_inter
    have hy_norm : qNorm p y = qNorm p v0 * ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2) := by
      rw [hy_eq, qNorm_mul]; simp [qNorm, qJ]
    rw [hn0] at hy_norm
    intro hpdvd
    have hny_eq : qNorm p y = ((n0 * (a ^ 2 + 2 * b ^ 2) : ℤ) : ℚ) := by
      rw [hy_norm]; push_cast; ring
    exact hp_ndvd_y _ hny_eq (dvd_mul_of_dvd_left hpdvd _)
  -- (B) 2 does not divide n0
  have h2_ndvd_n0 : ¬ ((2 : ℤ) ∣ n0) := by
    intro h2dvd
    obtain ⟨c0, c1, c2, c3, hv0_eq⟩ := hv0O
    obtain ⟨n', hn', h4n'⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
    have hn'_eq : n' = n0 := by exact_mod_cast (hn'.symm.trans (hv0_eq ▸ hn0))
    have hev : (2 : ℤ) ∣ (((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
        (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4) := by
      have : ((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
          (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4 = n0 := by omega
      rw [this]; exact h2dvd
    obtain ⟨c0', c1', c2', c3', hv_div⟩ := qOfInt_div_qJ_of_even_norm hmod c0 c1 c2 c3 hev
    set v1 := qOfInt p c0' c1' c2' c3'
    have hv0_v1 : v0 = v1 * qJ p := hv0_eq.trans hv_div
    have hv1_ne : v1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hv0_v1; exact hv0_ne hv0_v1
    have hv1_inter : v1 * qJ p = x' * v1 := by
      have h1 : (v1 * qJ p) * qJ p = (x' * v1) * qJ p := by
        rw [← hv0_v1, hv0_inter, hv0_v1, mul_assoc]
      have h2 : (v1 * qJ p - x' * v1) * qJ p = 0 := by rw [sub_mul, h1, sub_self]
      have h3 : (v1 * qJ p - x' * v1) * (-2 : QAlg p) = 0 := by
        calc (v1 * qJ p - x' * v1) * (-2 : QAlg p)
            = (v1 * qJ p - x' * v1) * (qJ p * qJ p) := by rw [qJ_sq]
          _ = ((v1 * qJ p - x' * v1) * qJ p) * qJ p := by rw [mul_assoc]
          _ = 0 := by rw [h2, zero_mul]
      have h4 : v1 * qJ p - x' * v1 = 0 := qAlg_mul_neg_two_eq_zero h3
      exact sub_eq_zero.mp h4
    obtain ⟨n1, hn1⟩ := hO_qNorm_int v1 ⟨c0', c1', c2', c3', rfl⟩
    have hn0_2n1 : n0 = 2 * n1 := by
      have h1 : qNorm p v0 = qNorm p v1 * qNorm p (qJ p) := by rw [hv0_v1, qNorm_mul]
      rw [hn0, hn1] at h1
      have hqj : qNorm p (qJ p) = 2 := by simp [qNorm, qJ]
      rw [hqj] at h1
      exact_mod_cast (by linarith : (n0 : ℚ) = 2 * (n1 : ℚ))
    have hmin1 := hmin v1 ⟨⟨c0', c1', c2', c3', rfl⟩, hv1_ne, hv1_inter⟩ n1 hn1
    have hnat : n0.natAbs = 2 * n1.natAbs := by rw [hn0_2n1, Int.natAbs_mul]; simp
    omega
  -- (C) No odd prime l ≠ p divides n0!
  have hodd_ndvd_n0 : ∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ p → ¬ ((l : ℤ) ∣ n0) := by
    intro l hl hl2 hlp hldvd
    haveI : Fact l.Prime := ⟨hl⟩
    obtain ⟨c0, c1, c2, c3, hv0_eq⟩ := hv0O
    obtain ⟨x0, x1, x2, x3, hx'_eq⟩ := hx'O
    -- Primitivity: l does not divide all of c0, c1, c2, c3
    have hprim : ¬ ((l : ℤ) ∣ c0 ∧ (l : ℤ) ∣ c1 ∧ (l : ℤ) ∣ c2 ∧ (l : ℤ) ∣ c3) := by
      rintro ⟨⟨d0, rfl⟩, ⟨d1, rfl⟩, ⟨d2, rfl⟩, ⟨d3, rfl⟩⟩
      set v1 := qOfInt p d0 d1 d2 d3
      have hv0_l : v0 = (l : QAlg p) * v1 := by
        rw [hv0_eq]; ext <;> simp [qOfInt, v1] <;> ring
      have hv1_ne : v1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hv0_l; exact hv0_ne hv0_l
      have hv1_inter : v1 * qJ p = x' * v1 := by
        have h1 : (l : QAlg p) * (v1 * qJ p) = (l : QAlg p) * (x' * v1) := by
          have hcomm : (l : QAlg p) * x' = x' * (l : QAlg p) := by ext <;> simp <;> ring
          calc (l : QAlg p) * (v1 * qJ p) = ((l : QAlg p) * v1) * qJ p := by rw [mul_assoc]
            _ = v0 * qJ p := by rw [← hv0_l]
            _ = x' * v0 := hv0_inter
            _ = x' * ((l : QAlg p) * v1) := by rw [hv0_l]
            _ = (x' * (l : QAlg p)) * v1 := by rw [mul_assoc]
            _ = ((l : QAlg p) * x') * v1 := by rw [hcomm]
            _ = (l : QAlg p) * (x' * v1) := by rw [mul_assoc]
        exact qAlg_nat_mul_cancel hl.ne_zero h1
      obtain ⟨n1, hn1⟩ := hO_qNorm_int v1 ⟨d0, d1, d2, d3, rfl⟩
      have hn0_l2 : n0 = (l : ℤ) ^ 2 * n1 := by
        have h1 : qNorm p v0 = qNorm p (l : QAlg p) * qNorm p v1 := by rw [hv0_l, qNorm_mul]
        rw [hn0, hn1] at h1
        have hlq : qNorm p (l : QAlg p) = (l : ℚ) ^ 2 := by simp [qNorm]
        rw [hlq] at h1
        exact_mod_cast h1
      have hmin1 := hmin v1 ⟨⟨d0, d1, d2, d3, rfl⟩, hv1_ne, hv1_inter⟩ n1 hn1
      have hnat : n0.natAbs = l ^ 2 * n1.natAbs := by
        rw [hn0_l2, Int.natAbs_mul, Int.natAbs_pow]; simp
      have hk_eq : n0.natAbs = kmin := hkmin
      have hl_ge3 : 3 ≤ l := by have := hl.two_le; omega
      have hl_sq : 9 ≤ l ^ 2 := by nlinarith
      nlinarith
    -- Work in ZMod l using doubled integer coordinates:
    -- W = 2*c0 + c1, X = c1, Y = 2*c2 + c3, Z = c3 (so 2*v0 = W + X*i + Y*j + Z*k)
    let W : ZMod l := ((2 * c0 + c1 : ℤ) : ZMod l)
    let X : ZMod l := (c1 : ZMod l)
    let Y : ZMod l := ((2 * c2 + c3 : ℤ) : ZMod l)
    let Z : ZMod l := (c3 : ZMod l)
    let W' : ZMod l := ((2 * x0 + x1 : ℤ) : ZMod l)
    let X' : ZMod l := (x1 : ZMod l)
    let Y' : ZMod l := ((2 * x2 + x3 : ℤ) : ZMod l)
    let Z' : ZMod l := (x3 : ZMod l)
    let pl : ZMod l := (p : ZMod l)
    have h2l : (2 : ZMod l) ≠ 0 := by
      intro h
      have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
      have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have := hl.two_le
      omega
    have hpl : pl ≠ 0 := by
      intro h
      have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp h
      exact hlp ((hp.eq_one_or_self_of_dvd l hdvd).resolve_left hl.ne_one)
    -- Nonzero mod l: not all W, X, Y, Z are 0
    have hnz : W ≠ 0 ∨ X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
      by_contra hall
      push_neg at hall
      obtain ⟨hW, hX, hY, hZ⟩ := hall
      have hd1 : (l : ℤ) ∣ c1 := (ZMod.intCast_zmod_eq_zero_iff_dvd c1 l).mp hX
      have hd3 : (l : ℤ) ∣ c3 := (ZMod.intCast_zmod_eq_zero_iff_dvd c3 l).mp hZ
      have hd0 : (l : ℤ) ∣ c0 := by
        have h2c0 : (2 : ZMod l) * (c0 : ZMod l) = 0 := by
          have h1 : (2 : ZMod l) * (c0 : ZMod l) + (c1 : ZMod l) = 0 := by
            simpa [W] using hW
          have hX' : (c1 : ZMod l) = 0 := hX
          rw [hX', add_zero] at h1; exact h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c0 l).mp
          ((mul_eq_zero.mp h2c0).resolve_left h2l)
      have hd2 : (l : ℤ) ∣ c2 := by
        have h2c2 : (2 : ZMod l) * (c2 : ZMod l) = 0 := by
          have h1 : (2 : ZMod l) * (c2 : ZMod l) + (c3 : ZMod l) = 0 := by
            simpa [Y] using hY
          have hZ' : (c3 : ZMod l) = 0 := hZ
          rw [hZ', add_zero] at h1; exact h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c2 l).mp
          ((mul_eq_zero.mp h2c2).resolve_left h2l)
      exact hprim ⟨hd0, hd1, hd2, hd3⟩
    -- Norm mod l is 0: W^2 + 2 Y^2 - p (X^2 + 2 Z^2) = 0
    have hnorm0 : W ^ 2 + 2 * Y ^ 2 - pl * (X ^ 2 + 2 * Z ^ 2) = 0 := by
      obtain ⟨n', hn', h4n'⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
      have hn'_eq : n' = n0 := by exact_mod_cast (hn'.symm.trans (hv0_eq ▸ hn0))
      rw [hn'_eq] at h4n'
      have hld : (l : ℤ) ∣ (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
          (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) := by
        rw [← h4n']; exact dvd_mul_of_dvd_right hldvd 4
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hld
      simpa [W, X, Y, Z, pl] using hcast
    -- Intertwining equations v0 * j = x' * v0 mod l (scaled by 4):
    -- 2*(2 v0) * j = (2 x') * (2 v0)
    -- LHS: 2*(-2 Y - 2 Z i + W j + X k)
    -- RHS: (W' + X' i + Y' j + Z' k)(W + X i + Y j + Z k)
    have hint_re : 2 * (-2 * Y) = W' * W + pl * X' * X - 2 * Y' * Y + 2 * pl * Z' * Z := by
      have hre := congrArg QuaternionAlgebra.re hv0_inter
      rw [hv0_eq, hx'_eq] at hre
      simp only [qOfInt, qJ, QuaternionAlgebra.re_mul] at hre
      have hintZ : 2 * (-2 * (2 * c2 + c3)) =
          (2 * x0 + x1) * (2 * c0 + c1) + (p : ℤ) * x1 * c1 -
            2 * (2 * x2 + x3) * (2 * c2 + c3) + 2 * (p : ℤ) * x3 * c3 := by
        have hQ : (2 * (-2 * ((2 * c2 + c3 : ℤ) : ℚ))) =
            (((2 * x0 + x1 : ℤ) : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ) +
              (p : ℚ) * (x1 : ℚ) * (c1 : ℚ) -
              2 * ((2 * x2 + x3 : ℤ) : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ) +
              2 * (p : ℚ) * (x3 : ℚ) * (c3 : ℚ)) := by
          push_cast; linear_combination 4 * hre
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hint_imI : 2 * (-2 * Z) = W' * X + X' * W + 2 * Y' * Z - 2 * Z' * Y := by
      have hI := congrArg QuaternionAlgebra.imI hv0_inter
      rw [hv0_eq, hx'_eq] at hI
      simp only [qOfInt, qJ, QuaternionAlgebra.imI_mul] at hI
      have hintZ : 2 * (-2 * c3) =
          (2 * x0 + x1) * c1 + x1 * (2 * c0 + c1) +
            2 * (2 * x2 + x3) * c3 - 2 * x3 * (2 * c2 + c3) := by
        have hQ : (2 * (-2 * (c3 : ℚ))) =
            (((2 * x0 + x1 : ℤ) : ℚ) * (c1 : ℚ) + (x1 : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ) +
              2 * ((2 * x2 + x3 : ℤ) : ℚ) * (c3 : ℚ) -
              2 * (x3 : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ)) := by
          push_cast; linear_combination 4 * hI
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hint_imJ : 2 * W = W' * Y + pl * X' * Z + Y' * W - pl * Z' * X := by
      have hJ := congrArg QuaternionAlgebra.imJ hv0_inter
      rw [hv0_eq, hx'_eq] at hJ
      simp only [qOfInt, qJ, QuaternionAlgebra.imJ_mul] at hJ
      have hintZ : 2 * (2 * c0 + c1) =
          (2 * x0 + x1) * (2 * c2 + c3) + (p : ℤ) * x1 * c3 +
            (2 * x2 + x3) * (2 * c0 + c1) - (p : ℤ) * x3 * c1 := by
        have hQ : (2 * ((2 * c0 + c1 : ℤ) : ℚ)) =
            (((2 * x0 + x1 : ℤ) : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ) +
              (p : ℚ) * (x1 : ℚ) * (c3 : ℚ) +
              ((2 * x2 + x3 : ℤ) : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ) -
              (p : ℚ) * (x3 : ℚ) * (c1 : ℚ)) := by
          push_cast; linear_combination 4 * hJ
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hint_imK : 2 * X = W' * Z + X' * Y - Y' * X + Z' * W := by
      have hK := congrArg QuaternionAlgebra.imK hv0_inter
      rw [hv0_eq, hx'_eq] at hK
      simp only [qOfInt, qJ, QuaternionAlgebra.imK_mul] at hK
      have hintZ : 2 * c1 =
          (2 * x0 + x1) * c3 + x1 * (2 * c2 + c3) -
            (2 * x2 + x3) * c1 + x3 * (2 * c0 + c1) := by
        have hQ : (2 * (c1 : ℚ)) =
            (((2 * x0 + x1 : ℤ) : ℚ) * (c3 : ℚ) + (x1 : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ) -
              ((2 * x2 + x3 : ℤ) : ℚ) * (c1 : ℚ) +
              (x3 : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ)) := by
          push_cast; linear_combination 4 * hK
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hex_lam : ∃ lam : ZMod l, lam ^ 2 = -2 ∧ W = lam * Y ∧ X = lam * Z :=
      zmod_intertwine_lam hl2 hlp hp hnz hnorm0 hint_re hint_imI hint_imJ hint_imK
    obtain ⟨lam, hlam2, hlamW, hlamX⟩ := hex_lam
    -- Lift lam : ZMod l to an integer m : ℤ
    set m : ℤ := (lam.val : ℤ)
    have hm_cast : (m : ZMod l) = lam := by simp [m]
    -- Show v0 * (j - m) ∈ l • O!
    -- Wait: v0 * (j - m) = qOfInt p d0 d1 d2 d3 where l | d0, d1, d2, d3!
    have hprod_eq : v0 * (qJ p - (m : QAlg p)) =
        qOfInt p (-2 * c2 - m * c0) (-2 * c3 - m * c1) (c0 - m * c2) (c1 - m * c3) := by
      rw [hv0_eq]; ext <;> simp [qOfInt, qJ] <;> ring
    have hd1 : (l : ℤ) ∣ (-2 * c3 - m * c1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hm_cast]
      change -2 * Z - lam * X = 0
      rw [hlamX]; linear_combination -Z * hlam2
    have hd3 : (l : ℤ) ∣ (c1 - m * c3) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hm_cast]
      change X - lam * Z = 0
      rw [hlamX]; ring
    have hd0 : (l : ℤ) ∣ (-2 * c2 - m * c0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmul0 : (2 : ZMod l) * ((-2 * c2 - m * c0 : ℤ) : ZMod l) = 0 := by
        have hW_eq : (2 : ZMod l) * ((-2 * c2 - m * c0 : ℤ) : ZMod l) =
            -2 * Y - lam * W + (2 * Z + lam * X) := by
          push_cast; rw [hm_cast]; simp only [W, X, Y, Z]; push_cast; ring
        rw [hW_eq, hlamW, hlamX]
        linear_combination -(Y - Z) * hlam2
      exact (mul_eq_zero.mp hmul0).resolve_left h2l
    have hd2 : (l : ℤ) ∣ (c0 - m * c2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmul0 : (2 : ZMod l) * ((c0 - m * c2 : ℤ) : ZMod l) = 0 := by
        have hY_eq : (2 : ZMod l) * ((c0 - m * c2 : ℤ) : ZMod l) = W - lam * Y - (X - lam * Z) := by
          push_cast; rw [hm_cast]; simp only [W, X, Y, Z]; push_cast; ring
        rw [hY_eq, hlamW, hlamX]; ring
      exact (mul_eq_zero.mp hmul0).resolve_left h2l
    obtain ⟨e0, he0⟩ := hd0
    obtain ⟨e1, he1⟩ := hd1
    obtain ⟨e2, he2⟩ := hd2
    obtain ⟨e3, he3⟩ := hd3
    set v1 := qOfInt p e0 e1 e2 e3
    have hv1_eq : (l : QAlg p) * v1 = v0 * (qJ p - (m : QAlg p)) := by
      have he0Q : (-2 * (c2 : ℚ) - (m : ℚ) * (c0 : ℚ)) = (l : ℚ) * (e0 : ℚ) := by
        exact_mod_cast he0
      have he1Q : (-2 * (c3 : ℚ) - (m : ℚ) * (c1 : ℚ)) = (l : ℚ) * (e1 : ℚ) := by
        exact_mod_cast he1
      have he2Q : ((c0 : ℚ) - (m : ℚ) * (c2 : ℚ)) = (l : ℚ) * (e2 : ℚ) := by
        exact_mod_cast he2
      have he3Q : ((c1 : ℚ) - (m : ℚ) * (c3 : ℚ)) = (l : ℚ) * (e3 : ℚ) := by
        exact_mod_cast he3
      rw [hprod_eq]
      ext <;> simp only [v1, qOfInt, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast,
        QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast,
        QuaternionAlgebra.imK_natCast] <;> push_cast <;> linarith
    have hv1_inter : v1 * qJ p = x' * v1 := by
      have h1 : (l : QAlg p) * (v1 * qJ p) = (l : QAlg p) * (x' * v1) := by
        have hcomm_l : (l : QAlg p) * x' = x' * (l : QAlg p) := by ext <;> simp <;> ring
        have hcomm_j : (qJ p - (m : QAlg p)) * qJ p = qJ p * (qJ p - (m : QAlg p)) := by
          ext <;> simp [qJ] <;> ring
        calc (l : QAlg p) * (v1 * qJ p) = ((l : QAlg p) * v1) * qJ p := by rw [mul_assoc]
          _ = v0 * ((qJ p - (m : QAlg p)) * qJ p) := by rw [hv1_eq, mul_assoc]
          _ = (v0 * qJ p) * (qJ p - (m : QAlg p)) := by rw [hcomm_j, ← mul_assoc]
          _ = (x' * v0) * (qJ p - (m : QAlg p)) := by rw [hv0_inter]
          _ = x' * ((l : QAlg p) * v1) := by rw [mul_assoc, ← hv1_eq]
          _ = (x' * (l : QAlg p)) * v1 := by rw [← mul_assoc]
          _ = ((l : QAlg p) * x') * v1 := by rw [hcomm_l]
          _ = (l : QAlg p) * (x' * v1) := by rw [mul_assoc]
      exact qAlg_nat_mul_cancel hl.ne_zero h1
    obtain ⟨a, b, hv1_gen⟩ := hM_gen v1 ⟨e0, e1, e2, e3, rfl⟩ hv1_inter
    -- Cancel v0 on the left from v0 * (l * (a + b j)) = v0 * (j - m)!
    have hmul_eq : v0 * ((l : QAlg p) * ((a : QAlg p) + (b : QAlg p) * qJ p)) =
        v0 * (qJ p - (m : QAlg p)) := by
      have hcomm : v0 * (l : QAlg p) = (l : QAlg p) * v0 := by ext <;> simp <;> ring
      rw [← mul_assoc, hcomm, mul_assoc, ← hv1_gen, hv1_eq]
    have hq0_ne : qNorm p v0 ≠ 0 := (qNorm_eq_zero_iff hp hmod v0).not.mpr hv0_ne
    let v0inv : QAlg p := (qNorm p v0)⁻¹ • qConj v0
    have hv0_inv_mul : v0inv * v0 = 1 := by
      have h1 := qConj_mul_q v0
      have hmul : v0inv * v0 = (qNorm p v0)⁻¹ • (qConj v0 * v0) := by
        simp only [v0inv, Algebra.smul_mul_assoc]
      rw [hmul, h1]
      ext <;> simp [hq0_ne]
    have hcoeff : (l : QAlg p) * ((a : QAlg p) + (b : QAlg p) * qJ p) = qJ p - (m : QAlg p) := by
      calc _ = v0inv * (v0 * ((l : QAlg p) * ((a : QAlg p) + (b : QAlg p) * qJ p))) := by
            rw [← mul_assoc, hv0_inv_mul, one_mul]
        _ = v0inv * (v0 * (qJ p - (m : QAlg p))) := by rw [hmul_eq]
        _ = qJ p - (m : QAlg p) := by rw [← mul_assoc, hv0_inv_mul, one_mul]
    have hJcoeff := congrArg QuaternionAlgebra.imJ hcoeff
    simp [qJ] at hJcoeff
    have hZ : (l : ℤ) * b = 1 := by exact_mod_cast hJcoeff
    have hdvd1 : (l : ℤ) ∣ 1 := ⟨b, hZ.symm⟩
    have hle1 : l ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1
      simpa using Nat.le_of_dvd (by norm_num) this
    exact absurd hle1 (by have := hl.two_le; omega)
  -- Therefore n0.natAbs = 1, so n0 = 1 ∨ n0 = -1!
  have hnat1 : n0.natAbs = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ n0.natAbs := by omega
    obtain ⟨l, hl_prime, hl_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n0.natAbs ≠ 1)
    have hl_dvdZ : (l : ℤ) ∣ n0 := Int.natCast_dvd.mpr hl_dvd
    by_cases hl2 : l = 2
    · subst hl2; exact h2_ndvd_n0 hl_dvdZ
    · by_cases hlp : l = p
      · subst hlp; exact hp_ndvd_n0 hl_dvdZ
      · exact hodd_ndvd_n0 l hl_prime hl2 hlp hl_dvdZ
  have hn0_pm : n0 = 1 ∨ n0 = -1 := Int.natAbs_eq_iff.mp hnat1
  refine ⟨v0, hv0O, ?_, hv0_inter⟩
  rcases hn0_pm with rfl | rfl
  · left; simpa using hn0
  · right; simpa using hn0

/-! ### Section 4: `Γ_PSU`, Discreteness, Cocompactness (Minkowski), and `r(w_2) = 2` on `Disk` -/

private lemma qOfInt_mul {p : ℕ} (hmod : p % 24 = 13) (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) :
    ∃ c0 c1 c2 c3 : ℤ, qOfInt p a0 a1 a2 a3 * qOfInt p b0 b1 b2 b3 = qOfInt p c0 c1 c2 c3 := by
  set k : ℤ := (((p - 1) / 4 : ℕ) : ℤ)
  have hpQ : (p : ℚ) = 4 * (k : ℚ) + 1 := by
    have : (p : ℤ) = 4 * k + 1 := by omega
    exact_mod_cast this
  refine ⟨a0 * b0 + k * a1 * b1 - 2 * a2 * b2 - 2 * a2 * b3 + 2 * k * a3 * b3,
    a0 * b1 + a1 * b0 + a1 * b1 + 2 * a2 * b3 - 2 * a3 * b2,
    a0 * b2 + k * a1 * b3 + a2 * b0 + a2 * b1 - k * a3 * b1,
    a0 * b3 + a1 * b2 + a1 * b3 - a2 * b1 + a3 * b0, ?_⟩
  ext <;> simp only [qOfInt, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, hpQ] <;> push_cast <;> ring

private noncomputable def qToSU (p : ℕ) (q : QAlg p) (hq : qNorm p q = 1) : SU11 :=
  ⟨qAlpha q, qBeta p q, by
    have := qNorm_eq_normSq_sub q
    rw [hq] at this
    simpa using this.symm⟩

private lemma qToSU_mul {p : ℕ} {q₁ q₂ : QAlg p} (h₁ : qNorm p q₁ = 1) (h₂ : qNorm p q₂ = 1) :
    qToSU p (q₁ * q₂) (by rw [qNorm_mul, h₁, h₂, mul_one]) = qToSU p q₁ h₁ * qToSU p q₂ h₂ := by
  apply SU11.ext
  · exact qAlpha_mul q₁ q₂
  · exact qBeta_mul q₁ q₂

private def gammaSU (p : ℕ) (hmod : p % 24 = 13) : Subgroup SU11 where
  carrier := { g | ∃ c0 c1 c2 c3 : ℤ, ∃ hq : qNorm p (qOfInt p c0 c1 c2 c3) = 1,
    g = qToSU p (qOfInt p c0 c1 c2 c3) hq }
  one_mem' := by
    refine ⟨1, 0, 0, 0, by simp [qNorm, qOfInt], ?_⟩
    apply SU11.ext <;> simp [qToSU, qAlpha, qBeta, qOfInt]
  mul_mem' := by
    rintro _ _ ⟨a0, a1, a2, a3, ha, rfl⟩ ⟨b0, b1, b2, b3, hb, rfl⟩
    obtain ⟨c0, c1, c2, c3, hmul⟩ := qOfInt_mul hmod a0 a1 a2 a3 b0 b1 b2 b3
    have hc : qNorm p (qOfInt p c0 c1 c2 c3) = 1 := by
      rw [← hmul, qNorm_mul, ha, hb, mul_one]
    refine ⟨c0, c1, c2, c3, hc, ?_⟩
    rw [← qToSU_mul ha hb]
    apply SU11.ext <;> simp [qToSU, hmul]
  inv_mem' := by
    rintro _ ⟨a0, a1, a2, a3, ha, rfl⟩
    refine ⟨a0 + a1, -a1, -a2, -a3, ?_, ?_⟩
    · rw [← qConj_qOfInt]; simpa [qNorm, qConj] using ha
    · apply SU11.ext
      · simp only [SU11.inv_α, qToSU, qAlpha, qOfInt, star_add, star_mul, Complex.star_def,
          Complex.conj_I, Complex.conj_ofReal, map_ratCast]
        push_cast; ring
      · simp only [SU11.inv_β, qToSU, qBeta, qOfInt]
        push_cast; ring

private def gammaPSU (p : ℕ) (hmod : p % 24 = 13) : Subgroup PSU11 :=
  (gammaSU p hmod).map (QuotientGroup.mk' SU11.signSubgroup)

private lemma gammaSU_conjW2 {p : ℕ} (hmod : p % 24 = 13) {g : SU11}
    (hg : g ∈ gammaSU p hmod) : SU11.conjW2SU g ∈ gammaSU p hmod := by
  obtain ⟨c0, c1, c2, c3, hq, rfl⟩ := hg
  have hq' : qNorm p (qOfInt p (c0 + c1) (-c1) (c2 + c3) (-c3)) = 1 := by
    have : qNorm p (qOfInt p (c0 + c1) (-c1) (c2 + c3) (-c3)) = qNorm p (qOfInt p c0 c1 c2 c3) := by
      simp only [qNorm, qOfInt]; push_cast; ring
    rw [this, hq]
  refine ⟨c0 + c1, -c1, c2 + c3, -c3, hq', ?_⟩
  apply SU11.ext <;> simp [SU11.conjW2SU, qToSU, qAlpha, qBeta, qOfInt] <;> push_cast <;> ring

private lemma gammaPSU_conjW2 {p : ℕ} (hmod : p % 24 = 13) {g : PSU11}
    (hg : g ∈ gammaPSU p hmod) : conjW2 g ∈ gammaPSU p hmod := by
  obtain ⟨u, hu, rfl⟩ := hg
  exact ⟨SU11.conjW2SU u, gammaSU_conjW2 hmod hu, rfl⟩

private lemma gammaSU_discrete {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) (M : ℝ) :
    Set.Finite { g : SU11 | g ∈ gammaSU p hmod ∧ Complex.normSq g.α ≤ M } := by
  -- Bound integer coordinates (c0, c1, c2, c3) in terms of M
  set K : ℤ := Int.ceil (4 * max M 1) + 4
  have hK_ge : 4 * max M 1 ≤ (K : ℝ) := by
    have h1 := Int.le_ceil (4 * max M 1)
    have h2 : (K : ℝ) = (Int.ceil (4 * max M 1) : ℝ) + 4 := by simp [K]
    linarith
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K)
  let f : ℤ × ℤ × ℤ × ℤ → SU11 := fun t =>
    if h : qNorm p (qOfInt p t.1 t.2.1 t.2.2.1 t.2.2.2) = 1 then
      qToSU p (qOfInt p t.1 t.2.1 t.2.2.1 t.2.2.2) h
    else 1
  refine (box.finite_toSet.image f).subset ?_
  rintro g ⟨⟨c0, c1, c2, c3, hq, rfl⟩, hM⟩
  refine ⟨(c0, c1, c2, c3), ?_, by simp [f, hq]⟩
  have hnormSq : Complex.normSq (qAlpha (qOfInt p c0 c1 c2 c3)) =
      (((2 * c0 + c1 : ℤ) : ℝ) ^ 2 + 2 * ((2 * c2 + c3 : ℤ) : ℝ) ^ 2) / 4 := by
    simp only [qAlpha, qOfInt, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast; nlinarith
  have hnormSq_le : Complex.normSq (qAlpha (qOfInt p c0 c1 c2 c3)) ≤ max M 1 :=
    le_trans hM (le_max_left _ _)
  have hA2B2 : ((2 * c0 + c1 : ℤ) : ℝ) ^ 2 + 2 * ((2 * c2 + c3 : ℤ) : ℝ) ^ 2 ≤ (K : ℝ) := by
    linarith
  have hA2B2Z : (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 ≤ K := by exact_mod_cast hA2B2
  have hnorm_eq : (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
      (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) = 4 := by
    obtain ⟨n, hn, h4n⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
    have : n = 1 := by exact_mod_cast (hn.symm.trans hq)
    omega
  have hp_ge1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.one_le
  have hK_nn : 0 ≤ K := by
    have : (0 : ℝ) ≤ (K : ℝ) := by linarith [le_max_right M 1]
    exact_mod_cast this
  have hbd_sq : ∀ x : ℤ, x ^ 2 ≤ K → -K ≤ x ∧ x ≤ K := by
    intro x hx
    constructor <;> nlinarith
  have hA : -K ≤ 2 * c0 + c1 ∧ 2 * c0 + c1 ≤ K := hbd_sq _ (by nlinarith)
  have hB : -K ≤ 2 * c2 + c3 ∧ 2 * c2 + c3 ≤ K := hbd_sq _ (by nlinarith)
  have hc1_sq : c1 ^ 2 ≤ K := by nlinarith
  have hc3_sq : c3 ^ 2 ≤ K := by nlinarith
  have hc1 : -K ≤ c1 ∧ c1 ≤ K := hbd_sq _ hc1_sq
  have hc3 : -K ≤ c3 ∧ c3 ≤ K := hbd_sq _ hc3_sq
  have hc0 : -K ≤ c0 ∧ c0 ≤ K := by omega
  have hc2 : -K ≤ c2 ∧ c2 ≤ K := by omega
  simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hc0, hc1, hc2, hc3⟩

/-! #### Cocompactness of `gammaSU` via Minkowski's Convex Body Theorem -/

private noncomputable def latMat1 (p : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1 / 2, 0, 0;
     0, 0, Real.sqrt 2, Real.sqrt 2 / 2;
     0, Real.sqrt p / 2, 0, 0;
     0, 0, 0, -(Real.sqrt p * Real.sqrt 2 / 2)]

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have hfin : ((3 : Fin 4).val = 3) ∧
      (Fin.succ (0 : Fin 3) = 1) ∧ (Fin.succ (1 : Fin 3) = 2) ∧ (Fin.succ (2 : Fin 3) = 3) ∧
      (Fin.succAbove (0 : Fin 4) 0 = 1) ∧ (Fin.succAbove (0 : Fin 4) 1 = 2) ∧ (Fin.succAbove (0 : Fin 4) 2 = 3) ∧
      (Fin.succAbove (1 : Fin 4) 0 = 0) ∧ (Fin.succAbove (1 : Fin 4) 1 = 2) ∧ (Fin.succAbove (1 : Fin 4) 2 = 3) ∧
      (Fin.succAbove (2 : Fin 4) 0 = 0) ∧ (Fin.succAbove (2 : Fin 4) 1 = 1) ∧ (Fin.succAbove (2 : Fin 4) 2 = 3) ∧
      (Fin.succAbove (3 : Fin 4) 0 = 0) ∧ (Fin.succAbove (3 : Fin 4) 1 = 1) ∧ (Fin.succAbove (3 : Fin 4) 2 = 2) := by
    decide
  rcases hfin with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  ring

private lemma det_latMat1 (p : ℕ) : (latMat1 p).det = (p : ℝ) / 2 := by
  rw [det_fin_four]
  simp [latMat1]
  ring_nf
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring

private noncomputable def leftMulMat (h : SU11) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a0 := h.α.re; let a1 := h.α.im; let b0 := h.β.re; let b1 := h.β.im
  !![a0, -a1, b0, b1;
     a1, a0, b1, -b0;
     b0, b1, a0, -a1;
     b1, -b0, a1, a0]

private lemma det_leftMulMat (h : SU11) : (leftMulMat h).det = 1 := by
  rw [det_fin_four]
  simp only [leftMulMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  have hdet : h.α.re ^ 2 + h.α.im ^ 2 - (h.β.re ^ 2 + h.β.im ^ 2) = 1 := by
    have := h.det_eq
    simp only [Complex.normSq_apply] at this
    nlinarith
  linear_combination (h.α.re ^ 2 + h.α.im ^ 2 - (h.β.re ^ 2 + h.β.im ^ 2) + 1) * hdet

private lemma leftMulMat_mulVec_q (p : ℕ) (h : SU11) (c : Fin 4 → ℤ) :
    let q := qOfInt p (c 0) (c 1) (c 2) (c 3)
    let v := (leftMulMat h * latMat1 p).mulVec (fun i => (c i : ℝ))
    let α' := h.α * qAlpha q + h.β * star (qBeta p q)
    let β' := h.α * qBeta p q + h.β * star (qAlpha q)
    v 0 = α'.re ∧ v 1 = α'.im ∧ v 2 = β'.re ∧ v 3 = β'.im := by
  intro q v α' β'
  have hv : v = (leftMulMat h).mulVec ((latMat1 p).mulVec (fun i => (c i : ℝ))) := by
    simp only [v, Matrix.mulVec_mulVec]
  have h1 : (latMat1 p).mulVec (fun i => (c i : ℝ)) =
      ![(qAlpha q).re, (qAlpha q).im, (qBeta p q).re, (qBeta p q).im] := by
    ext i
    fin_cases i <;>
      simp [latMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, q, qOfInt, qAlpha, qBeta] <;>
      ring
  rw [hv, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [leftMulMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, α', β',
      Complex.star_def] <;> ring

private lemma minkowski_short_elem {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) (h : SU11) :
    ∃ (c : Fin 4 → ℤ), qOfInt p (c 0) (c 1) (c 2) (c 3) ≠ 0 ∧
      let q := qOfInt p (c 0) (c 1) (c 2) (c 3)
      let α' := h.α * qAlpha q + h.β * star (qBeta p q)
      let β' := h.α * qBeta p q + h.β * star (qAlpha q)
      |α'.re| < (p : ℝ) + 2 ∧ |α'.im| < (p : ℝ) + 2 ∧
      |β'.re| < (p : ℝ) + 2 ∧ |β'.im| < (p : ℝ) + 2 := by
  set A : Matrix (Fin 4) (Fin 4) ℝ := leftMulMat h * latMat1 p
  have hAdet : A.det = (p : ℝ) / 2 := by
    simp only [A, Matrix.det_mul, det_leftMulMat, det_latMat1, one_mul]
  have hAdet_ne : A.det ≠ 0 := by
    rw [hAdet]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    linarith
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let eA : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A hAunit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A hAunit, Matrix.toLin'_one])
  let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map eA
  have hMatb : Matrix.of b = Aᵀ := by
    ext i j
    simp [b, eA, Matrix.of_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hvol_fund : MeasureTheory.volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal ((p : ℝ) / 2) := by
    rw [ZSpan.volume_fundamentalDomain, hMatb, Matrix.det_transpose, hAdet]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
    rw [abs_of_nonneg hp_nn]
  set R : ℝ := (p : ℝ) + 2
  have hR_pos : 0 < R := by positivity
  let s : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Ioo (-R) R
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have := hx i (Set.mem_univ i)
    simp only [Set.mem_Ioo, Pi.neg_apply] at this ⊢
    constructor <;> linarith
  have hs_conv : Convex ℝ s := convex_pi fun _ _ => convex_Ioo (-R) R
  have hvol_s : MeasureTheory.volume s = ENNReal.ofReal ((2 * R) ^ 4) := by
    change MeasureTheory.volume (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-R) R) = _
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
    ring_nf
  have hlt : MeasureTheory.volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      MeasureTheory.volume s := by
    rw [hvol_fund, hvol_s, Module.finrank_fin_fun]
    have h2pow : (2 : ENNReal) ^ 4 = ENNReal.ofReal (16 : ℝ) := by norm_num
    rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have : (2 * R) ^ 4 = 16 * ((p : ℝ) + 2) ^ 4 := by simp [R]; ring
    rw [this]
    nlinarith [sq_nonneg (p : ℝ), sq_nonneg ((p : ℝ) + 2)]
  have hfund0 := ZSpan.isAddFundamentalDomain b (MeasureTheory.volume : MeasureTheory.Measure (Fin 4 → ℝ))
  let L : AddSubgroup (Fin 4 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hfund : MeasureTheory.IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) MeasureTheory.volume :=
    ⟨hfund0.nullMeasurableSet, hfund0.ae_covers, hfund0.aedisjoint⟩
  have hsurj : Function.Surjective (fun c : Fin 4 → ℤ =>
      (⟨∑ i : Fin 4, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩ : L)) := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span ℤ (Set.range b) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, Subtype.ext hc⟩
  haveI : Countable L := hsurj.countable
  obtain ⟨⟨x, hx_mem⟩, hx_ne, hx_s⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hs_symm hs_conv hlt
  have hx_ne0 : x ≠ 0 := fun h0 => hx_ne (Subtype.ext h0)
  have hx_span : x ∈ Submodule.span ℤ (Set.range b) := hx_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨c, hc⟩ := hx_span
  have hx_eq : x = A.mulVec (fun i => (c i : ℝ)) := by
    rw [← hc]
    ext j
    simp [b, eA, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, zsmul_eq_mul, mul_comm]
  have hq_ne : qOfInt p (c 0) (c 1) (c 2) (c 3) ≠ 0 := by
    intro h0
    have hc0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
      have hre := congrArg QuaternionAlgebra.re h0
      have hI := congrArg QuaternionAlgebra.imI h0
      have hJ := congrArg QuaternionAlgebra.imJ h0
      have hK := congrArg QuaternionAlgebra.imK h0
      simp only [qOfInt, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at hre hI hJ hK
      have hc1 : c 1 = 0 := by exact_mod_cast (by linarith : ((c 1 : ℤ) : ℚ) = 0)
      have hc3 : c 3 = 0 := by exact_mod_cast (by linarith : ((c 3 : ℤ) : ℚ) = 0)
      rw [hc1] at hre; rw [hc3] at hJ
      have hc0' : c 0 = 0 := by exact_mod_cast (by linarith : ((c 0 : ℤ) : ℚ) = 0)
      have hc2' : c 2 = 0 := by exact_mod_cast (by linarith : ((c 2 : ℤ) : ℚ) = 0)
      exact ⟨hc0', hc1, hc2', hc3⟩
    apply hx_ne0
    rw [hx_eq]
    have hfun : (fun i : Fin 4 => (c i : ℝ)) = 0 := by
      ext i; fin_cases i <;> simp [hc0]
    rw [hfun, Matrix.mulVec_zero]
  obtain ⟨hv0, hv1, hv2, hv3⟩ := leftMulMat_mulVec_q p h c
  have hbd : ∀ i : Fin 4, |x i| < R := fun i => abs_lt.mpr (hx_s i (Set.mem_univ i))
  refine ⟨c, hq_ne, ?_, ?_, ?_, ?_⟩
  · rw [← hv0, ← hx_eq]; exact hbd 0
  · rw [← hv1, ← hx_eq]; exact hbd 1
  · rw [← hv2, ← hx_eq]; exact hbd 2
  · rw [← hv3, ← hx_eq]; exact hbd 3

private theorem gammaSU_cocompact {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∃ R : ℝ, R < 1 ∧ ∀ z : Disk, ∃ g ∈ gammaSU p hmod,
      Complex.normSq (Disk.actSU g z).1 ≤ R := by
  set M0 : ℕ := 2 * (p + 2) ^ 2
  -- Finite type of (N, residue class mod N) with 1 ≤ |N| ≤ M0
  let NormType := { N : ℤ // N ≠ 0 ∧ N.natAbs ≤ M0 }
  haveI : Finite NormType := by
    have hsub : Set.Finite { N : ℤ | N ≠ 0 ∧ N.natAbs ≤ M0 } :=
      (Finset.Icc (-(M0 : ℤ)) (M0 : ℤ)).finite_toSet.subset (fun N ⟨_, hle⟩ => by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega)
    exact hsub.to_subtype
  haveI : ∀ N : NormType, NeZero N.1.natAbs := fun N => ⟨Int.natAbs_ne_zero.mpr N.2.1⟩
  let Idx := Σ N : NormType, (Fin 4 → ZMod N.1.natAbs)
  haveI : Finite Idx := inferInstance
  let Attainable (idx : Idx) : Prop :=
    ∃ c : Fin 4 → ℤ, qNorm p (qOfInt p (c 0) (c 1) (c 2) (c 3)) = (idx.1.1 : ℚ) ∧
      ∀ i : Fin 4, (c i : ZMod idx.1.1.natAbs) = idx.2 i
  classical
  let rep (idx : Idx) : Fin 4 → ℤ :=
    if h : Attainable idx then Classical.choose h else 0
  let repBound (idx : Idx) : ℝ :=
    let q0 := qOfInt p (rep idx 0) (rep idx 1) (rep idx 2) (rep idx 3)
    Complex.normSq (qAlpha q0) + Complex.normSq (qBeta p q0)
  -- Uniform bound B over the finite type Idx
  have hfin_range : (Set.range repBound).Finite := Set.finite_range repBound
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ idx : Idx, repBound idx ≤ B := by
    refine ⟨max 1 (hfin_range.toFinset.sup' (by
      have h1M0 : (1 : ℤ).natAbs ≤ M0 := by
        simp only [M0, Int.natAbs_one]
        have : 1 ≤ (p + 2) ^ 2 := Nat.one_le_pow 2 (p + 2) (by omega)
        omega
      refine ⟨repBound ⟨⟨1, by norm_num, h1M0⟩, 0⟩, ?_⟩
      exact hfin_range.mem_toFinset.mpr ⟨_, rfl⟩) id), le_max_left _ _, fun idx => ?_⟩
    exact le_trans (Finset.le_sup' id (hfin_range.mem_toFinset.mpr ⟨idx, rfl⟩)) (le_max_right _ _)
  set R0 : ℝ := (p : ℝ) + 2
  set C : ℝ := 8 * R0 ^ 2 * B
  have hC_ge : 1 ≤ C := by
    have hR0 : 1 ≤ R0 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      simp only [R0]; linarith
    have hCdef : C = 8 * R0 ^ 2 * B := rfl
    nlinarith [hB.1]
  refine ⟨1 - 1 / (C + 1), sub_lt_self 1 (by positivity), ?_⟩
  intro z
  set h : SU11 := Disk.transTo z
  obtain ⟨c, hq_ne, h0, h1, h2, h3⟩ := minkowski_short_elem hp hmod h⁻¹
  set q := qOfInt p (c 0) (c 1) (c 2) (c 3)
  set α' := h⁻¹.α * qAlpha q + h⁻¹.β * star (qBeta p q)
  set β' := h⁻¹.α * qBeta p q + h⁻¹.β * star (qAlpha q)
  have hnormSq_α' : Complex.normSq α' < 2 * R0 ^ 2 := by
    rw [Complex.normSq_apply]
    have ha : α'.re ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h0)
    have hb : α'.im ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h1)
    nlinarith
  have hnormSq_β' : Complex.normSq β' < 2 * R0 ^ 2 := by
    rw [Complex.normSq_apply]
    have ha : β'.re ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h2)
    have hb : β'.im ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h3)
    nlinarith
  obtain ⟨N, hNq, _⟩ := qNorm_qOfInt_int hmod (c 0) (c 1) (c 2) (c 3)
  have hN_ne : N ≠ 0 := by
    intro h0N
    have : qNorm p q = 0 := by rw [hNq, h0N]; simp
    exact hq_ne ((qNorm_eq_zero_iff hp hmod q).mp this)
  have hN_eq_sub : (N : ℝ) = Complex.normSq α' - Complex.normSq β' := by
    have h1 := SU11.normSq_mul_sub h⁻¹.α h⁻¹.β (qAlpha q) (qBeta p q)
    rw [h⁻¹.det_eq, one_mul, ← qNorm_eq_normSq_sub q, hNq] at h1
    simpa [α', β'] using h1.symm
  have hN_le : N.natAbs ≤ M0 := by
    have habs : |(N : ℝ)| < (M0 : ℝ) := by
      rw [hN_eq_sub, abs_lt]
      have hnn1 : 0 ≤ Complex.normSq α' := Complex.normSq_nonneg _
      have hnn2 : 0 ≤ Complex.normSq β' := Complex.normSq_nonneg _
      have hM0R : (M0 : ℝ) = 2 * R0 ^ 2 := by simp [M0, R0]
      constructor <;> linarith
    have hnatR : (N.natAbs : ℝ) < (M0 : ℝ) := by
      have : (N.natAbs : ℝ) = |(N : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    have hnat : N.natAbs < M0 := by exact_mod_cast hnatR
    omega
  let idx : Idx := ⟨⟨N, hN_ne, hN_le⟩, fun i => (c i : ZMod N.natAbs)⟩
  have hatt : Attainable idx := ⟨c, hNq, fun _ => rfl⟩
  have hrep_spec := Classical.choose_spec hatt
  set c0 := rep idx
  have hc0_eq : c0 = Classical.choose hatt := by simp [c0, rep, hatt]
  rw [← hc0_eq] at hrep_spec
  set q0 := qOfInt p (c0 0) (c0 1) (c0 2) (c0 3)
  -- c i - c0 i is divisible by N for all i
  have hdvd : ∀ i : Fin 4, N ∣ (c i - c0 i) := by
    intro i
    have hz : ((c i - c0 i : ℤ) : ZMod N.natAbs) = 0 := by
      push_cast; rw [hrep_spec.2 i]; simp [idx]
    have hnat_dvd : (N.natAbs : ℤ) ∣ (c i - c0 i) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (c i - c0 i) N.natAbs).mp hz
    exact Int.natAbs_dvd.mp hnat_dvd
  choose r hr using hdvd
  set qr := qOfInt p (r 0) (r 1) (r 2) (r 3)
  have hq_sub : q = q0 + (N : QAlg p) * qr := by
    ext <;> simp only [q, q0, qr, qOfInt, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_intCast, QuaternionAlgebra.imI_intCast, QuaternionAlgebra.imJ_intCast,
      QuaternionAlgebra.imK_intCast] <;>
    (have hr0 : ((c 0 : ℚ) - (c0 0 : ℚ)) = (N : ℚ) * (r 0 : ℚ) := by exact_mod_cast hr 0;
     have hr1 : ((c 1 : ℚ) - (c0 1 : ℚ)) = (N : ℚ) * (r 1 : ℚ) := by exact_mod_cast hr 1;
     have hr2 : ((c 2 : ℚ) - (c0 2 : ℚ)) = (N : ℚ) * (r 2 : ℚ) := by exact_mod_cast hr 2;
     have hr3 : ((c 3 : ℚ) - (c0 3 : ℚ)) = (N : ℚ) * (r 3 : ℚ) := by exact_mod_cast hr 3;
     linarith)
  -- γ := 1 + qr * qConj q0 ∈ O, and γ * q0 = q, so qNorm p γ = 1!
  set γ : QAlg p := 1 + qr * qConj q0
  have hγO : ∃ d0 d1 d2 d3 : ℤ, γ = qOfInt p d0 d1 d2 d3 := by
    have hconj : qConj q0 = qOfInt p (c0 0 + c0 1) (-c0 1) (-c0 2) (-c0 3) :=
      qConj_qOfInt p (c0 0) (c0 1) (c0 2) (c0 3)
    obtain ⟨m0, m1, m2, m3, hm⟩ := qOfInt_mul hmod (r 0) (r 1) (r 2) (r 3)
      (c0 0 + c0 1) (-c0 1) (-c0 2) (-c0 3)
    refine ⟨1 + m0, m1, m2, m3, ?_⟩
    have h1 : (1 : QAlg p) = qOfInt p 1 0 0 0 := by ext <;> simp [qOfInt]
    rw [show γ = 1 + qr * qConj q0 from rfl, hconj, hm, h1]
    ext <;> simp [qOfInt] <;> ring
  have hγ_mul : γ * q0 = q := by
    rw [show γ = 1 + qr * qConj q0 from rfl, add_mul, one_mul, mul_assoc, qConj_mul_q q0,
      hrep_spec.1, hq_sub]
    have hsc : qr * ⟨(N : ℚ), 0, 0, 0⟩ = (N : QAlg p) * qr := by ext <;> simp <;> ring
    rw [hsc]
  have hγ_norm : qNorm p γ = 1 := by
    have h1 : qNorm p γ * qNorm p q0 = qNorm p q := by rw [← qNorm_mul, hγ_mul]
    rw [hrep_spec.1, hNq] at h1
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN_ne
    exact mul_right_cancel₀ hNQ (by linarith)
  set gSU : SU11 := qToSU p γ hγ_norm
  have hgSU_mem : gSU ∈ gammaSU p hmod := by
    obtain ⟨d0, d1, d2, d3, hd⟩ := hγO
    refine ⟨d0, d1, d2, d3, hd ▸ hγ_norm, ?_⟩
    apply SU11.ext <;> simp [gSU, qToSU, hd]
  -- Bound normSq (h⁻¹ * gSU).α via (h⁻¹ * gSU) * q0 = h⁻¹ * q!
  set u := h⁻¹ * gSU
  have hu_mul_α : u.α * qAlpha q0 + u.β * star (qBeta p q0) = α' := by
    have hα : qAlpha q = qAlpha γ * qAlpha q0 + qBeta p γ * star (qBeta p q0) := by
      rw [← hγ_mul]; exact qAlpha_mul γ q0
    have hβ : qBeta p q = qAlpha γ * qBeta p q0 + qBeta p γ * star (qAlpha q0) := by
      rw [← hγ_mul]; exact qBeta_mul γ q0
    simp only [u, α', gSU, qToSU, SU11.mul_α, SU11.mul_β, hα, hβ, star_add, star_mul, star_star]
    ring
  have hu_mul_β : u.α * qBeta p q0 + u.β * star (qAlpha q0) = β' := by
    have hα : qAlpha q = qAlpha γ * qAlpha q0 + qBeta p γ * star (qBeta p q0) := by
      rw [← hγ_mul]; exact qAlpha_mul γ q0
    have hβ : qBeta p q = qAlpha γ * qBeta p q0 + qBeta p γ * star (qAlpha q0) := by
      rw [← hγ_mul]; exact qBeta_mul γ q0
    simp only [u, β', gSU, qToSU, SU11.mul_α, SU11.mul_β, hα, hβ, star_add, star_mul, star_star]
    ring
  have huα_eq : (N : ℂ) * u.α = α' * star (qAlpha q0) - β' * star (qBeta p q0) := by
    have hdet0 : qAlpha q0 * star (qAlpha q0) - qBeta p q0 * star (qBeta p q0) = (N : ℂ) := by
      have h1 := qNorm_eq_normSq_sub q0
      rw [hrep_spec.1] at h1
      have ha : qAlpha q0 * star (qAlpha q0) = (Complex.normSq (qAlpha q0) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hb : qBeta p q0 * star (qBeta p q0) = (Complex.normSq (qBeta p q0) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [ha, hb, ← Complex.ofReal_sub, ← h1]
      simp [idx]
    linear_combination star (qAlpha q0) * hu_mul_α - star (qBeta p q0) * hu_mul_β - u.α * hdet0
  have huα_bd : Complex.normSq u.α ≤ C := by
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hpos : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN_ne
      have hsq : (1 : ℤ) ≤ N ^ 2 := by
        have h1 : (N.natAbs : ℤ) ^ 2 = N ^ 2 := Int.natAbs_sq N
        have h2 : (1 : ℤ) ≤ (N.natAbs : ℤ) := by exact_mod_cast hpos
        nlinarith
      exact_mod_cast hsq
    have hNsq : Complex.normSq ((N : ℂ) * u.α) = (N : ℝ) ^ 2 * Complex.normSq u.α := by
      rw [map_mul, Complex.normSq_intCast, sq]
    have htri : Complex.normSq (α' * star (qAlpha q0) - β' * star (qBeta p q0)) ≤
        2 * (Complex.normSq α' * Complex.normSq (qAlpha q0) +
          Complex.normSq β' * Complex.normSq (qBeta p q0)) := by
      have hsub : ∀ x y : ℂ, Complex.normSq (x - y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
        intro x y
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        nlinarith [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
      have h1 := hsub (α' * star (qAlpha q0)) (β' * star (qBeta p q0))
      simpa [map_mul, Complex.normSq_conj] using h1
    have hrepB : Complex.normSq (qAlpha q0) + Complex.normSq (qBeta p q0) ≤ B := hB.2 idx
    have hnn1 : 0 ≤ Complex.normSq (qAlpha q0) := Complex.normSq_nonneg _
    have hnn2 : 0 ≤ Complex.normSq (qBeta p q0) := Complex.normSq_nonneg _
    have hnn3 : 0 ≤ Complex.normSq u.α := Complex.normSq_nonneg _
    have hstep : Complex.normSq ((N : ℂ) * u.α) ≤ C := by
      rw [huα_eq]
      calc Complex.normSq (α' * star (qAlpha q0) - β' * star (qBeta p q0))
          ≤ 2 * (Complex.normSq α' * Complex.normSq (qAlpha q0) +
              Complex.normSq β' * Complex.normSq (qBeta p q0)) := htri
        _ ≤ 2 * (2 * R0 ^ 2 * Complex.normSq (qAlpha q0) +
              2 * R0 ^ 2 * Complex.normSq (qBeta p q0)) := by nlinarith
        _ = 4 * R0 ^ 2 * (Complex.normSq (qAlpha q0) + Complex.normSq (qBeta p q0)) := by ring
        _ ≤ 4 * R0 ^ 2 * B := by nlinarith
        _ ≤ C := by simp only [C]; nlinarith [hB.1]
    rw [hNsq] at hstep
    nlinarith
  -- Now act by gSU⁻¹ on z = actSU h zero!
  refine ⟨gSU⁻¹, (gammaSU p hmod).inv_mem hgSU_mem, ?_⟩
  have hact : Disk.actSU gSU⁻¹ z = Disk.actSU u⁻¹ Disk.zero := by
    have hz : z = Disk.actSU h Disk.zero := (Disk.actSU_transTo_zero z).symm
    rw [hz, ← Disk.actSU_mul]
    have : u⁻¹ = gSU⁻¹ * h := by simp [u]
    rw [this]
  rw [hact, Disk.normSq_actSU_zero]
  have huinv : Complex.normSq u⁻¹.α = Complex.normSq u.α := by simp [Complex.normSq_conj]
  rw [huinv]
  have hpos : 0 < Complex.normSq u.α := Complex.normSq_pos.mpr (SU11.alpha_ne_zero u)
  have hle : 1 / (C + 1) ≤ 1 / Complex.normSq u.α :=
    one_div_le_one_div_of_le hpos (by linarith)
  linarith

/-! #### Exact `w_2`-fixed points on `gammaPSU \ Disk` (`r(w_2) = 2`) -/

private def w2SU : SU11 := ⟨Complex.I, 0, by simp⟩

private lemma actSU_w2SU (z : Disk) : Disk.actSU w2SU z = Disk.neg z := by
  ext
  simp only [Disk.actSU, w2SU, Disk.neg, star_zero, zero_mul, zero_add, add_zero,
    Complex.star_def, Complex.conj_I]
  rw [div_neg, mul_div_cancel_left₀ _ Complex.I_ne_zero]

private lemma w2SU_sq : w2SU * w2SU = SU11.negOne := by
  apply SU11.ext <;> simp [w2SU, SU11.negOne, Complex.I_mul_I]

private lemma w2SU_inv : w2SU⁻¹ = SU11.negOne * w2SU := by
  apply SU11.ext <;> simp [w2SU, SU11.negOne, Complex.star_def, Complex.conj_I]

private lemma w2SU_conj (u : SU11) : w2SU * u * w2SU⁻¹ = SU11.conjW2SU u := by
  apply SU11.ext
  · change (w2SU * u * w2SU⁻¹).α = u.α
    simp only [SU11.mul_α, SU11.inv_α, SU11.inv_β, w2SU,
      Complex.star_def, Complex.conj_I, star_zero, mul_zero, add_zero, zero_mul, neg_zero]
    linear_combination -u.α * Complex.I_sq
  · change (w2SU * u * w2SU⁻¹).β = -u.β
    simp only [SU11.mul_β, SU11.inv_α, SU11.inv_β, w2SU,
      Complex.star_def, Complex.conj_I, map_neg, neg_neg, mul_zero, add_zero, zero_mul, neg_zero, zero_add]
    linear_combination u.β * Complex.I_sq

private lemma negOne_comm (g : SU11) : SU11.negOne * g = g * SU11.negOne := by
  rw [SU11.negOne_mul, SU11.mul_negOne]

private lemma gammaPSU_free_action {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (htf : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g)
    {g : PSU11} (hg : g ∈ gammaPSU p hmod) {z : Disk} (hfix : Disk.act g z = z) : g = 1 := by
  by_contra hne
  obtain ⟨u, hu, rfl⟩ := hg
  set t : SU11 := Disk.transTo z
  set v : SU11 := t⁻¹ * u * t
  have hv_fix0 : Disk.actSU v Disk.zero = Disk.zero := by
    rw [show v = t⁻¹ * u * t from rfl, Disk.actSU_mul, Disk.actSU_mul, Disk.actSU_transTo_zero]
    have hu_fix : Disk.actSU u z = z := hfix
    rw [hu_fix, ← Disk.actSU_transTo_zero z, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
  have hv_β0 : v.β = 0 := by
    have h0 := congrArg Subtype.val hv_fix0
    simp only [Disk.actSU, Disk.zero, mul_zero, zero_add, div_eq_zero_iff] at h0
    exact h0.resolve_right (by simp [SU11.alpha_ne_zero v])
  have hv_pow_β0 : ∀ n : ℕ, (v ^ n).β = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      simp [SU11.mul_β, ih, hv_β0]
  have hv_pow_α1 : ∀ n : ℕ, Complex.normSq (v ^ n).α = 1 := by
    intro n
    have := (v ^ n).det_eq
    rw [hv_pow_β0 n, Complex.normSq_zero, sub_zero] at this
    exact this
  -- For every n, u^n = t * v^n * t⁻¹, so Complex.normSq (u^n).α is uniformly bounded!
  set M : ℝ := 4 * Complex.normSq t.α ^ 2
  have hun_bd : ∀ n : ℕ, Complex.normSq (u ^ n).α ≤ M := by
    intro n
    have hun_eq : u ^ n = t * (v ^ n) * t⁻¹ := by
      have hu_eq : u = t * v * t⁻¹ := by simp only [v]; group
      rw [hu_eq, conj_pow]
    rw [hun_eq]
    have hα : (t * v ^ n * t⁻¹).α = t.α * (v ^ n).α * star t.α - t.β * star (v ^ n).α * star t.β := by
      simp [SU11.mul_α, SU11.mul_β, hv_pow_β0 n]; ring
    rw [hα]
    have hsub : ∀ x y : ℂ, Complex.normSq (x - y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
      intro x y
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
    have h1 := hsub (t.α * (v ^ n).α * star t.α) (t.β * star (v ^ n).α * star t.β)
    simp only [map_mul, Complex.star_def, Complex.normSq_conj, hv_pow_α1 n, mul_one] at h1
    have hβ_le : Complex.normSq t.β ≤ Complex.normSq t.α := by linarith [t.det_eq]
    have hnn : 0 ≤ Complex.normSq t.β := Complex.normSq_nonneg _
    have hMdef : M = 4 * Complex.normSq t.α ^ 2 := rfl
    simp only [Complex.star_def]
    nlinarith
  have hfin : Set.Finite (Set.range (fun n : ℕ => u ^ n)) := by
    refine (gammaSU_discrete hp hmod M).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨(gammaSU p hmod).pow_mem hu n, hun_bd n⟩
  have hnotinj : ¬ Function.Injective (fun n : ℕ => u ^ n) := by
    intro hinj
    exact Set.infinite_range_of_injective hinj hfin
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨m, n, heq, hmn⟩ := hnotinj
  have hpow1 : ∃ k : ℕ, 0 < k ∧ u ^ k = 1 := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine ⟨n - m, by omega, ?_⟩
      have : u ^ m * u ^ (n - m) = u ^ m * 1 := by rw [← pow_add, Nat.add_sub_of_le hlt.le, heq, mul_one]
      exact mul_left_cancel this
    · refine ⟨m - n, by omega, ?_⟩
      have : u ^ n * u ^ (m - n) = u ^ n * 1 := by rw [← pow_add, Nat.add_sub_of_le hgt.le, ← heq, mul_one]
      exact mul_left_cancel this
  obtain ⟨k, hk, huk⟩ := hpow1
  have hfinord : IsOfFinOrder (QuotientGroup.mk u : PSU11) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk, ?_⟩
    rw [← QuotientGroup.mk_pow, huk]
    rfl
  exact htf _ ⟨u, hu, rfl⟩ hne hfinord

private lemma su11_involution_re_zero {M : SU11} (hsq : M * M ∈ SU11.signSubgroup)
    (hnot : M ∉ SU11.signSubgroup) : M.α.re = 0 := by
  rcases hsq with h1 | hneg
  · exfalso
    have hβ0 : 2 * (M.α.re : ℂ) * M.β = 0 := by
      have h := congrArg SU11.β h1
      simp only [SU11.mul_β, SU11.one_β] at h
      have hsum : M.α + star M.α = (2 * M.α.re : ℂ) := by
        apply Complex.ext <;> simp [Complex.star_def] <;> ring
      linear_combination h - M.β * hsum
    rcases mul_eq_zero.mp hβ0 with h2re | hβ
    · have hre0 : M.α.re = 0 := by
        have : (M.α.re : ℂ) = 0 := (mul_eq_zero.mp h2re).resolve_left (by norm_num)
        exact_mod_cast this
      have hα1 := congrArg (fun g => g.α.re) h1
      simp only [SU11.mul_α, SU11.one_α, Complex.add_re, Complex.mul_re, Complex.one_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hre0] at hα1
      have hdet := M.det_eq
      simp only [Complex.normSq_apply, hre0] at hdet
      linarith
    · have hαsq : M.α * M.α = 1 := by
        have h := congrArg SU11.α h1
        simpa [SU11.mul_α, hβ] using h
      have hpm : M.α = 1 ∨ M.α = -1 := mul_self_eq_one_iff.mp hαsq
      rcases hpm with hα1 | hαn1
      · exact hnot (Or.inl (by apply SU11.ext <;> simp [hα1, hβ]))
      · exact hnot (Or.inr (by apply SU11.ext <;> simp [SU11.negOne, hαn1, hβ]))
  · have hαn1 := congrArg (fun g => g.α.re) hneg
    simp only [SU11.mul_α, SU11.negOne, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.one_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hαn1
    have hdet := M.det_eq
    simp only [Complex.normSq_apply] at hdet
    nlinarith

private lemma su11_re_zero_exists_unique_fix (M : SU11) (hre : M.α.re = 0) :
    ∃! z : Disk, Disk.actSU M z = z := by
  -- Existence: M.α = I * a with a^2 = 1 + |β|^2 ≥ 1
  set a : ℝ := M.α.im
  have hα_eq : M.α = Complex.I * (a : ℂ) := by
    apply Complex.ext <;> simp [a, hre]
  have ha2 : a ^ 2 - Complex.normSq M.β = 1 := by
    have := M.det_eq
    rw [Complex.normSq_apply, hre] at this
    nlinarith
  set sgn : ℝ := if 0 ≤ a then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hasgn_pos : 1 ≤ |a| := by
    have : 1 ≤ |a| ^ 2 := by rw [sq_abs]; linarith [Complex.normSq_nonneg M.β]
    nlinarith [abs_nonneg a]
  have hden_ne : a + sgn ≠ 0 := by
    simp only [sgn]; split_ifs with h
    · linarith
    · linarith
  have hden_sq : (a + sgn) ^ 2 > Complex.normSq M.β := by
    have : a * sgn = |a| := by
      simp only [sgn]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    nlinarith
  let z0 : Disk := ⟨Complex.I * M.β / ((a + sgn : ℝ) : ℂ), by
    rw [map_div₀, map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    have hpos : 0 < (a + sgn) * (a + sgn) := mul_self_pos.mpr hden_ne
    rw [div_lt_one hpos]
    nlinarith⟩
  have hz0_fix : Disk.actSU M z0 = z0 := by
    ext
    have hd1 : star M.β * z0.1 + star M.α ≠ 0 := Disk.denom_ne_zero M z0
    simp only [Disk.actSU, z0, hα_eq] at hd1 ⊢
    have hd2 : ((a + sgn : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    have hβnorm : star M.β * M.β = (Complex.normSq M.β : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hβeq : (Complex.normSq M.β : ℂ) = ((a : ℂ) ^ 2 - 1) := by
      have : Complex.normSq M.β = a ^ 2 - 1 := by linarith
      rw [this]; push_cast; ring
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    rw [div_eq_div_iff hd1 hd2]
    have hLHS : (Complex.I * ↑a * (Complex.I * M.β / ↑(a + sgn)) + M.β) * ↑(a + sgn) =
        (sgn : ℂ) * M.β := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd2]
      push_cast
      linear_combination (a : ℂ) * M.β * Complex.I_sq
    have hRHS : Complex.I * M.β * (star M.β * (Complex.I * M.β / ↑(a + sgn)) + star (Complex.I * ↑a)) *
        ↑(a + sgn) = (sgn : ℂ) * M.β * ↑(a + sgn) := by
      have h1 : Complex.I * M.β * (star M.β * (Complex.I * M.β / ↑(a + sgn)) + star (Complex.I * ↑a)) *
          ↑(a + sgn) =
          Complex.I * M.β * (star M.β * (Complex.I * M.β) + star (Complex.I * ↑a) * ↑(a + sgn)) := by
        rw [mul_assoc (Complex.I * M.β), add_mul, mul_assoc (star M.β), div_mul_cancel₀ _ hd2]
      rw [h1]
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hstar : (starRingEnd ℂ) M.β * M.β = (a : ℂ) ^ 2 - 1 := by
        simpa [Complex.star_def] using hβnorm.trans hβeq
      push_cast
      linear_combination (Complex.I ^ 2 * M.β) * hstar + (-M.β) * hsgnC +
        (M.β * ((a : ℂ) ^ 2 - 1) - M.β * (a : ℂ) * ((a : ℂ) + (sgn : ℂ))) * Complex.I_sq
    rw [hLHS]
    exact (mul_right_cancel₀ hd2 hRHS).symm
  refine ⟨z0, hz0_fix, ?_⟩
  intro z hz
  -- Conjugate M by transTo z0 so fixed point z0 becomes 0!
  set t := Disk.transTo z0
  set N := t⁻¹ * M * t
  have hN0 : Disk.actSU N Disk.zero = Disk.zero := by
    rw [show N = t⁻¹ * M * t from rfl, Disk.actSU_mul, Disk.actSU_mul, Disk.actSU_transTo_zero,
      hz0_fix, ← Disk.actSU_transTo_zero z0, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
  have hNβ : N.β = 0 := by
    have h0 := congrArg Subtype.val hN0
    simp only [Disk.actSU, Disk.zero, mul_zero, zero_add, div_eq_zero_iff] at h0
    exact h0.resolve_right (by simp [SU11.alpha_ne_zero N])
  have hMsq : M * M = SU11.negOne := by
    apply SU11.ext
    · simp only [SU11.mul_α, SU11.negOne, hα_eq]
      have hβnorm : M.β * star M.β = (Complex.normSq M.β : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hβnorm]
      have : (Complex.normSq M.β : ℂ) = (a : ℂ) ^ 2 - 1 := by
        have : Complex.normSq M.β = a ^ 2 - 1 := by linarith
        rw [this]; push_cast; ring
      rw [this]; ring_nf; simp
    · simp only [SU11.mul_β, SU11.negOne, hα_eq, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]; ring
  have hNsq : N * N = SU11.negOne := by
    calc N * N = t⁻¹ * (M * M) * t := by simp [N]; group
      _ = t⁻¹ * SU11.negOne * t := by rw [hMsq]
      _ = SU11.negOne := by
          rw [SU11.mul_negOne, ← SU11.negOne_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hNαsq : N.α * N.α = -1 := by
    have h := congrArg SU11.α hNsq
    simpa [SU11.mul_α, SU11.negOne, hNβ] using h
  have hNα_pm : N.α = Complex.I ∨ N.α = -Complex.I := by
    have : (N.α - Complex.I) * (N.α + Complex.I) = 0 := by
      linear_combination hNαsq - Complex.I_sq
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hN_neg : ∀ w : Disk, Disk.actSU N w = Disk.neg w := by
    intro w; ext
    rcases hNα_pm with hαI | hαnI
    · simp only [Disk.actSU, Disk.neg, hNβ, hαI, star_zero, zero_mul, zero_add, add_zero,
        Complex.star_def, Complex.conj_I]
      rw [div_neg, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    · simp only [Disk.actSU, Disk.neg, hNβ, hαnI, star_zero, zero_mul, zero_add, add_zero,
        star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_mul]
      rw [neg_div, mul_div_cancel_left₀ _ Complex.I_ne_zero]
  set w := Disk.actSU t⁻¹ z
  have hw_fix : Disk.actSU N w = w := by
    rw [show N = t⁻¹ * M * t from rfl, show w = Disk.actSU t⁻¹ z from rfl,
      ← Disk.actSU_mul, mul_assoc, mul_inv_cancel, mul_one, Disk.actSU_mul, hz]
  rw [hN_neg w] at hw_fix
  have hw0 : w = Disk.zero := by
    ext
    have h := congrArg Subtype.val hw_fix
    simp only [Disk.neg, Disk.zero] at h ⊢
    linear_combination -h / 2
  calc z = Disk.actSU t w := by
        rw [show w = Disk.actSU t⁻¹ z from rfl, ← Disk.actSU_mul, mul_inv_cancel, Disk.actSU_one]
    _ = Disk.actSU t Disk.zero := by rw [hw0]
    _ = z0 := Disk.actSU_transTo_zero z0

private lemma neg_pell_exists {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∃ r s : ℤ, r ^ 2 - (p : ℤ) * s ^ 2 = -1 := by
  -- Use Pell.Solution₁ + descent (same short proof as in R1.H2.R1)
  have hp_pos : 0 < p := hp.pos
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hp_nsqZ : ¬ IsSquare (p : ℤ) := by
    rintro ⟨k, hk⟩
    have hk' : p = k.natAbs * k.natAbs := by
      have h1 : (p : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
        rw [← sq, Int.natAbs_sq, sq]; exact hk
      exact_mod_cast h1
    have hpk : p ∣ k.natAbs := hp.dvd_mul.mp ⟨1, by omega⟩ |>.elim id id
    obtain ⟨m, hm⟩ := hpk
    rw [hm] at hk'
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hk'; omega
    have h2 : p * m * m = 1 := Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)
    have h3 : 2 ≤ p := hp.two_le
    have h4 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hpm : 2 ≤ p * m := by nlinarith
    nlinarith
  obtain ⟨sol, _, hy0⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hp_posZ hp_nsqZ
  have hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = 1 := by
    refine ⟨sol.y.natAbs, Int.natAbs_pos.mpr (by omega), sol.x.natAbs, ?_⟩
    rw [Int.natAbs_sq sol.x, Int.natAbs_sq sol.y]; exact sol.prop
  classical
  let y := Nat.find hex
  obtain ⟨hy_pos, x, hxy⟩ := Nat.find_spec hex
  have hy_min : ∀ y' < y, ¬ (0 < y' ∧ ∃ x' : ℕ, (x' : ℤ) ^ 2 - (p : ℤ) * (y' : ℤ) ^ 2 = 1) :=
    fun y' hlt => Nat.find_min hex hlt
  have hx_nat : x ^ 2 = p * y ^ 2 + 1 := by zify; linarith
  have hx_odd : x % 2 = 1 := by
    by_contra hev
    have h1 : x ^ 2 % 4 = 0 := by
      have : x = 2 * (x / 2) := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2) % 4 = 0 ∨ (p * y ^ 2) % 4 = 1 := by
      rcases Nat.even_or_odd y with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm]; ring_nf; omega
      · right
        have hp4 : p % 4 = 1 := by omega
        have hsq : (2 * m + 1) ^ 2 % 4 = 1 := by ring_nf; omega
        rw [hm, Nat.mul_mod, hp4, hsq]
    omega
  have hy_even : y % 2 = 0 := by
    by_contra hodd
    have h1 : x ^ 2 % 2 = 1 := by
      have : x = 2 * (x / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2 + 1) % 2 = 0 := by
      have hp2 : p % 2 = 1 := by omega
      have hy2 : y ^ 2 % 2 = 1 := by
        have : y = 2 * (y / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      rw [Nat.add_mod, Nat.mul_mod, hp2, hy2]
    omega
  set k := (x - 1) / 2
  set m := y / 2
  have hkm : k * (k + 1) = p * m ^ 2 := by
    have hx_eq : x = 2 * k + 1 := by omega
    have hy_eq : y = 2 * m := by omega
    rw [hx_eq, hy_eq] at hx_nat
    have h4 : 4 * (k * (k + 1)) + 1 = 4 * (p * m ^ 2) + 1 := by
      have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      have h2 : p * (2 * m) ^ 2 + 1 = 4 * (p * m ^ 2) + 1 := by ring
      linarith
    omega
  have isSq : ∀ u v t : ℕ, Nat.Coprime u v → u * v = t ^ 2 → IsSquare u := by
    intro u v t hcop h
    by_cases hu : u = 0
    · subst hu; exact ⟨0, rfl⟩
    set g := Nat.gcd u t
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (Nat.pos_of_ne_zero hu)
    obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u t
    obtain ⟨t', ht'⟩ := Nat.gcd_dvd_right u t
    have hcop_ut : Nat.Coprime u' t' := by
      have h1 := Nat.coprime_div_gcd_div_gcd hg_pos
      have hu_div : u / g = u' := by rw [hu', Nat.mul_div_cancel_left _ hg_pos]
      have ht_div : t / g = t' := by rw [ht', Nat.mul_div_cancel_left _ hg_pos]
      rwa [hu_div, ht_div] at h1
    have hmul : u' * v = g * (t' * t') := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (u' * v) = (g * u') * v := by ring
        _ = u * v := by rw [← hu']
        _ = t ^ 2 := h
        _ = (g * t') * (g * t') := by rw [sq, ht']
        _ = g * (g * (t' * t')) := by ring
    have hdvd1 : u' ∣ g := (hcop_ut.mul_right hcop_ut).dvd_of_dvd_mul_right ⟨v, hmul.symm⟩
    have hcop_gv : Nat.Coprime g v := (Nat.coprime_mul_iff_left.mp (hu' ▸ hcop)).1
    have hdvd2 : g ∣ u' := hcop_gv.dvd_of_dvd_mul_right ⟨t' * t', hmul⟩
    exact ⟨g, by rw [hu', Nat.dvd_antisymm hdvd1 hdvd2]⟩
  have hcop : Nat.Coprime k (k + 1) := by simp
  rcases hp.dvd_mul.mp ⟨m ^ 2, hkm⟩ with ⟨a, ha⟩ | ⟨a, ha⟩
  · exfalso
    have hprod : a * (k + 1) = m ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hp_pos (by rw [← hkm, ha]; ring)
    have hcop_a : Nat.Coprime a (k + 1) := by
      have : Nat.Coprime (p * a) (k + 1) := by rwa [← ha]
      exact (Nat.coprime_mul_iff_left.mp this).2
    obtain ⟨s, hs⟩ := isSq a (k + 1) m hcop_a hprod
    obtain ⟨r, hr⟩ := isSq (k + 1) a m hcop_a.symm (by rw [mul_comm, hprod])
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at ha; have : k = 0 := ha; have : 0 < m := by omega
        nlinarith [hp.pos]
      · exact h
    have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; simp at hs; omega)
    have hs_le : s ≤ m := by
      have : s * s ≤ m * m := by
        calc s * s = a := hs.symm
          _ ≤ a * (k + 1) := Nat.le_mul_of_pos_right a (by omega)
          _ = m * m := by rw [← sq, hprod]
      nlinarith
    refine hy_min s (by omega) ⟨hs_pos, r, ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) + 1 := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k + 1)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith
  · have hprod : k * a = m ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hp_pos (by rw [← hkm, ha]; ring)
    have hcop_a : Nat.Coprime k a := by
      have : Nat.Coprime k (p * a) := by rwa [← ha]
      exact (Nat.coprime_mul_iff_right.mp this).2
    obtain ⟨r, hr⟩ := isSq k a m hcop_a hprod
    obtain ⟨s, hs⟩ := isSq a k m hcop_a.symm (by rw [mul_comm, hprod])
    refine ⟨(r : ℤ), (s : ℤ), ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) + 1 = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith

private lemma qToSU_inj {p : ℕ} (hp : p.Prime) (q a : QAlg p)
    (hα : qAlpha q = qAlpha a) (hβ : qBeta p q = qBeta p a) : q = a := by
  have hre := congrArg Complex.re hα
  have him := congrArg Complex.im hα
  have hbre := congrArg Complex.re hβ
  have hbim := congrArg Complex.im hβ
  simp only [qAlpha, qBeta, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im] at hre him hbre hbim
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  have h1 : (q.re : ℝ) = (a.re : ℝ) := by linarith
  have h2 : (q.imJ : ℝ) = (a.imJ : ℝ) := mul_left_cancel₀ hs2 (by linarith)
  have h3 : (q.imI : ℝ) = (a.imI : ℝ) := mul_left_cancel₀ hsp (by linarith)
  have h4 : (q.imK : ℝ) = (a.imK : ℝ) := mul_left_cancel₀ (mul_ne_zero hsp hs2) (by linarith)
  ext
  · exact_mod_cast h1
  · exact_mod_cast h3
  · exact_mod_cast h2
  · exact_mod_cast h4

private lemma w2SU_mul_qToSU {p : ℕ} (q : QAlg p) (hq : qNorm p q = 1) :
    (w2SU * qToSU p q hq).α = qAlpha (qJ p * q) / (Real.sqrt 2 : ℂ) ∧
    (w2SU * qToSU p q hq).β = qBeta p (qJ p * q) / (Real.sqrt 2 : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [qAlpha_mul]
    simp only [w2SU, qToSU, SU11.mul_α, qAlpha, qBeta, qJ]
    push_cast; field_simp [hs2]; ring
  · rw [qBeta_mul]
    simp only [w2SU, qToSU, SU11.mul_β, qAlpha, qBeta, qJ]
    push_cast; field_simp [hs2]; ring

private lemma qToSU_inv_eq_conj {p : ℕ} (q : QAlg p) (hq : qNorm p q = 1) :
    (qToSU p q hq)⁻¹ = qToSU p (qConj q) (by simpa [qNorm, qConj] using hq) := by
  apply SU11.ext
  · simp only [SU11.inv_α, qToSU, qAlpha, qConj, star_add, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, map_ratCast]
    push_cast; ring
  · simp only [SU11.inv_β, qToSU, qBeta, qConj]
    push_cast; ring

private lemma su11_mul_div_sqrt2 {p : ℕ} (a b : QAlg p) (ha : qNorm p a = 1) (M : SU11)
    (hMα : M.α = qAlpha b / (Real.sqrt 2 : ℂ)) (hMβ : M.β = qBeta p b / (Real.sqrt 2 : ℂ)) :
    (qToSU p a ha * M).α = qAlpha (a * b) / (Real.sqrt 2 : ℂ) ∧
    (qToSU p a ha * M).β = qBeta p (a * b) / (Real.sqrt 2 : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [SU11.mul_α, hMα, hMβ, qAlpha_mul]
    simp only [qToSU, star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hs2]
  · rw [SU11.mul_β, hMα, hMβ, qBeta_mul]
    simp only [qToSU, star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hs2]

private lemma su11_div_sqrt2_mul {p : ℕ} (b a : QAlg p) (ha : qNorm p a = 1) (M : SU11)
    (hMα : M.α = qAlpha b / (Real.sqrt 2 : ℂ)) (hMβ : M.β = qBeta p b / (Real.sqrt 2 : ℂ)) :
    (M * qToSU p a ha).α = qAlpha (b * a) / (Real.sqrt 2 : ℂ) ∧
    (M * qToSU p a ha).β = qBeta p (b * a) / (Real.sqrt 2 : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [SU11.mul_α, hMα, hMβ, qAlpha_mul]
    simp only [qToSU]
    field_simp [hs2]
  · rw [SU11.mul_β, hMα, hMβ, qBeta_mul]
    simp only [qToSU]
    field_simp [hs2]

private lemma gammaPSU_w2_not_orbit_zero_alg {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (r s : ℤ) (hrs : r ^ 2 - (p : ℤ) * s ^ 2 = -1)
    (c0 c1 c2 c3 : ℤ) (hγn : qNorm p (qOfInt p c0 c1 c2 c3) = 1)
    (u0 x1 : QAlg p) (hu0_eq : u0 = qOfInt p (r - s) (2 * s) 0 0)
    (hx1_eq : x1 = -(u0 * qJ p * qConj u0))
    (hq_eq : x1 = qConj (qOfInt p c0 c1 c2 c3) * qJ p * qOfInt p c0 c1 c2 c3 ∨
      x1 = -(qConj (qOfInt p c0 c1 c2 c3) * qJ p * qOfInt p c0 c1 c2 c3)) : False := by
  have hu0_val : u0 = ⟨(r : ℚ), (s : ℚ), 0, 0⟩ := by
    rw [hu0_eq]; ext <;> simp [qOfInt] <;> ring
  have hu0_norm : qNorm p u0 = -1 := by
    rw [hu0_val]; simp only [qNorm]
    have : (r : ℚ) ^ 2 - (p : ℚ) * (s : ℚ) ^ 2 = -1 := by exact_mod_cast hrs
    linarith
  obtain ⟨γ, hγ_def⟩ : ∃ γ : QAlg p, γ = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
  rw [← hγ_def] at hγn hq_eq
  obtain ⟨w, hw_def⟩ : ∃ w : QAlg p, w = γ * u0 := ⟨_, rfl⟩
  have hw_norm : qNorm p w = -1 := by rw [hw_def, qNorm_mul, hγn, hu0_norm]; ring
  have hwO : ∃ d0 d1 d2 d3 : ℤ, w = qOfInt p d0 d1 d2 d3 := by
    rw [hw_def, hγ_def, hu0_eq]
    exact qOfInt_mul hmod c0 c1 c2 c3 (r - s) (2 * s) 0 0
  have hγ_inv : γ * qConj γ = 1 := by rw [q_mul_qConj, hγn]; ext <;> simp
  have hu0_inv : qConj u0 * u0 = -1 := by rw [qConj_mul_q, hu0_norm]; ext <;> simp
  have hw_comm : w * qJ p = qJ p * w ∨ w * qJ p = -(qJ p * w) := by
    have hLHS : γ * x1 * u0 = w * qJ p := by
      rw [hx1_eq]
      calc γ * -(u0 * qJ p * qConj u0) * u0
          = -(γ * u0 * qJ p * (qConj u0 * u0)) := by simp [mul_assoc]
        _ = -(w * qJ p * (-1 : QAlg p)) := by rw [← hw_def, hu0_inv]
        _ = w * qJ p := by simp [mul_assoc]
    rcases hq_eq with h | h
    · left
      rw [← hLHS, h]
      calc γ * (qConj γ * qJ p * γ) * u0 = (γ * qConj γ) * qJ p * (γ * u0) := by simp [mul_assoc]
        _ = qJ p * w := by rw [hγ_inv, one_mul, ← hw_def]
    · right
      rw [← hLHS, h]
      calc γ * -(qConj γ * qJ p * γ) * u0 = -((γ * qConj γ) * qJ p * (γ * u0)) := by simp [mul_assoc]
        _ = -(qJ p * w) := by rw [hγ_inv, one_mul, ← hw_def]
  rcases hw_comm with hcomm | hanti
  · obtain ⟨hwI, hwK⟩ := (commute_qJ_iff hp w).mp hcomm
    have hnn : 0 ≤ qNorm p w := by
      simp only [qNorm, hwI, hwK, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero]
      positivity
    linarith
  · have hw_re : w.re = 0 := by
      have hJ := congrArg QuaternionAlgebra.imJ hanti
      simp only [qJ, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_neg] at hJ
      linarith
    have hw_imJ : w.imJ = 0 := by
      have hre := congrArg QuaternionAlgebra.re hanti
      simp only [qJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg] at hre
      linarith
    obtain ⟨d0, d1, d2, d3, hwd⟩ := hwO
    rw [hwd] at hw_re hw_imJ hw_norm
    simp only [qOfInt] at hw_re hw_imJ
    have hd1 : d1 = -2 * d0 := by exact_mod_cast (by linarith : (d1 : ℚ) = -2 * (d0 : ℚ))
    have hd3 : d3 = -2 * d2 := by exact_mod_cast (by linarith : (d3 : ℚ) = -2 * (d2 : ℚ))
    have hp_eq : (p : ℤ) * (d0 ^ 2 + 2 * d2 ^ 2) = 1 := by
      have hQ : (p : ℚ) * ((d0 : ℚ) ^ 2 + 2 * (d2 : ℚ) ^ 2) = 1 := by
        simp only [qNorm, qOfInt, hd1, hd3] at hw_norm
        push_cast at hw_norm; linarith
      exact_mod_cast hQ
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨d0 ^ 2 + 2 * d2 ^ 2, hp_eq.symm⟩
    have hle : p ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1
      simpa using Nat.le_of_dvd (by norm_num) this
    have := hp.two_le; omega

private lemma gammaPSU_w2_not_orbit_zero {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (htf : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g)
    (r s : ℤ) (hrs : r ^ 2 - (p : ℤ) * s ^ 2 = -1)
    (u0 x1 q1 : QAlg p) (hu0_eq : u0 = qOfInt p (r - s) (2 * s) 0 0)
    (hx1_eq : x1 = -(u0 * qJ p * qConj u0))
    (hq1_norm : qNorm p q1 = 1) (hq1_mul : qJ p * q1 = x1)
    (g1SU : SU11) (hg1_eq : g1SU = qToSU p q1 hq1_norm) (hg1SU : g1SU ∈ gammaSU p hmod)
    (z1 : Disk) (hz1_fix : Disk.actSU (w2SU * g1SU) z1 = z1) :
    ∀ g ∈ gammaPSU p hmod, Disk.act g z1 ≠ Disk.zero := by
  rintro g ⟨γU, hγmem, rfl⟩ hact0
  rcases hγmem with ⟨c0, c1, c2, c3, hγn, hγU_def⟩
  have hγmem' : γU ∈ gammaSU p hmod := ⟨c0, c1, c2, c3, hγn, hγU_def⟩
  obtain ⟨M1, hM1_def⟩ : ∃ M1 : SU11, M1 = w2SU * g1SU := ⟨_, rfl⟩
  rw [← hM1_def] at hz1_fix
  obtain ⟨N, hN_def⟩ : ∃ N : SU11, N = γU⁻¹ * w2SU * γU := ⟨_, rfl⟩
  have hN_fix : Disk.actSU N z1 = z1 := by
    have hact0' : Disk.actSU γU z1 = Disk.zero := by
      rw [QuotientGroup.mk'_apply, Disk.act_mk] at hact0
      exact hact0
    have hz1_eq : z1 = Disk.actSU γU⁻¹ Disk.zero := by
      rw [← hact0', ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
    rw [hN_def, hz1_eq, ← Disk.actSU_mul]
    have hmul : γU⁻¹ * w2SU * γU * γU⁻¹ = γU⁻¹ * w2SU := by rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [hmul, Disk.actSU_mul, actSU_w2SU]
    simp [Disk.neg, Disk.zero]
  have hM1N_eq : M1 * N⁻¹ = SU11.conjW2SU (g1SU * γU⁻¹) * γU := by
    have hNinv : N⁻¹ = γU⁻¹ * w2SU⁻¹ * γU := by
      rw [hN_def]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hNinv, hM1_def]
    calc w2SU * g1SU * (γU⁻¹ * w2SU⁻¹ * γU)
        = (w2SU * (g1SU * γU⁻¹) * w2SU⁻¹) * γU := by simp only [mul_assoc]
      _ = SU11.conjW2SU (g1SU * γU⁻¹) * γU := by rw [w2SU_conj]
  have hM1N_mem : QuotientGroup.mk (M1 * N⁻¹) ∈ gammaPSU p hmod := by
    refine ⟨M1 * N⁻¹, ?_, QuotientGroup.mk'_apply SU11.signSubgroup (M1 * N⁻¹)⟩
    rw [hM1N_eq]
    exact (gammaSU p hmod).mul_mem
      (gammaSU_conjW2 hmod ((gammaSU p hmod).mul_mem hg1SU ((gammaSU p hmod).inv_mem hγmem')))
      hγmem'
  have hM1N_fix : Disk.actSU (M1 * N⁻¹) z1 = z1 := by
    rw [Disk.actSU_mul]
    have hNinv_fix : Disk.actSU N⁻¹ z1 = z1 := by
      calc Disk.actSU N⁻¹ z1 = Disk.actSU N⁻¹ (Disk.actSU N z1) := by rw [hN_fix]
        _ = z1 := by rw [← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
    rw [hNinv_fix, hz1_fix]
  have hM1N_one : QuotientGroup.mk (M1 * N⁻¹) = 1 :=
    gammaPSU_free_action hp hmod htf hM1N_mem (by rw [Disk.act_mk]; exact hM1N_fix)
  rw [QuotientGroup.eq_one_iff] at hM1N_one
  have hM1_pm_N : M1 = N ∨ M1 = SU11.negOne * N := by
    rcases hM1N_one with h | h
    · left; exact eq_of_mul_inv_eq_one h
    · right
      calc M1 = (M1 * N⁻¹) * N := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = SU11.negOne * N := by rw [h]
  obtain ⟨γ, hγ_def⟩ : ∃ γ : QAlg p, γ = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
  have hγn' : qNorm p γ = 1 := hγ_def ▸ hγn
  have hγU_def' : γU = qToSU p γ hγn' := by
    rw [hγU_def]; apply SU11.ext <;> simp [qToSU, hγ_def]
  have hN_pair : N.α = qAlpha (qConj γ * qJ p * γ) / (Real.sqrt 2 : ℂ) ∧
      N.β = qBeta p (qConj γ * qJ p * γ) / (Real.sqrt 2 : ℂ) := by
    have h1 := w2SU_mul_qToSU γ hγn'
    have h2 := su11_mul_div_sqrt2 (qConj γ) (qJ p * γ) (by simpa [qNorm, qConj] using hγn')
      (w2SU * qToSU p γ hγn') h1.1 h1.2
    have hN_eq : N = qToSU p (qConj γ) (by simpa [qNorm, qConj] using hγn') * (w2SU * qToSU p γ hγn') := by
      rw [hN_def, hγU_def', qToSU_inv_eq_conj, mul_assoc]
    rw [hN_eq]; simpa [mul_assoc] using h2
  have hM1_pair : M1.α = qAlpha x1 / (Real.sqrt 2 : ℂ) ∧ M1.β = qBeta p x1 / (Real.sqrt 2 : ℂ) := by
    have h1 := w2SU_mul_qToSU q1 hq1_norm
    rw [hq1_mul] at h1
    rw [hM1_def, hg1_eq]; exact h1
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq_eq : x1 = qConj γ * qJ p * γ ∨ x1 = -(qConj γ * qJ p * γ) := by
    rcases hM1_pm_N with h | h
    · left
      have hα := congrArg SU11.α h
      have hβ := congrArg SU11.β h
      rw [hM1_pair.1, hN_pair.1] at hα
      rw [hM1_pair.2, hN_pair.2] at hβ
      exact qToSU_inj hp _ _ ((div_left_inj' hs2).mp hα) ((div_left_inj' hs2).mp hβ)
    · right
      have hα := congrArg SU11.α h
      have hβ := congrArg SU11.β h
      rw [SU11.negOne_mul] at hα hβ
      simp only at hα hβ
      rw [hM1_pair.1, hN_pair.1] at hα
      rw [hM1_pair.2, hN_pair.2] at hβ
      have hα' : qAlpha x1 = qAlpha (-(qConj γ * qJ p * γ)) := by
        have : qAlpha x1 = -qAlpha (qConj γ * qJ p * γ) :=
          (div_left_inj' hs2).mp (by rw [neg_div]; exact hα)
        rw [this]; simp [qAlpha]; ring
      have hβ' : qBeta p x1 = qBeta p (-(qConj γ * qJ p * γ)) := by
        have : qBeta p x1 = -qBeta p (qConj γ * qJ p * γ) :=
          (div_left_inj' hs2).mp (by rw [neg_div]; exact hβ)
        rw [this]; simp [qBeta]; ring
      exact qToSU_inj hp _ _ hα' hβ'
  rw [hγ_def] at hq_eq
  exact gammaPSU_w2_not_orbit_zero_alg hp hmod r s hrs c0 c1 c2 c3 hγn u0 x1 hu0_eq hx1_eq hq_eq

private lemma gammaPSU_w2_case1 {p : ℕ} (hmod : p % 24 = 13)
    (q v x : QAlg p) (hqn : qNorm p q = 1) (hx : x = qJ p * q)
    (hvO : ∃ v0 v1 v2 v3 : ℤ, v = qOfInt p v0 v1 v2 v3) (hvn1 : qNorm p v = 1)
    (hv_conj : v * qJ p = x * v ∨ v * qJ p = -x * v)
    (M : SU11) (hM_def : M = w2SU * qToSU p q hqn) (hM_re : M.α.re = 0)
    (z : Disk) (hM_fix : Disk.actSU M z = z) :
    ∃ g ∈ gammaPSU p hmod, Disk.act g z = Disk.zero := by
  obtain ⟨v0, v1, v2, v3, hv_eq⟩ := hvO
  obtain ⟨vSU, hvSU_def⟩ : ∃ vSU : SU11, vSU = qToSU p v hvn1 := ⟨_, rfl⟩
  have hvSU_mem : vSU ∈ gammaSU p hmod :=
    ⟨v0, v1, v2, v3, hv_eq ▸ hvn1, by rw [hvSU_def]; apply SU11.ext <;> simp [qToSU, hv_eq]⟩
  have hv_inv : v * qConj v = 1 := by rw [q_mul_qConj, hvn1]; ext <;> simp
  have hM_pair : M.α = qAlpha x / (Real.sqrt 2 : ℂ) ∧ M.β = qBeta p x / (Real.sqrt 2 : ℂ) := by
    rw [hM_def, hx]; exact w2SU_mul_qToSU q hqn
  have hRHS_pair : (vSU * w2SU * vSU⁻¹).α = qAlpha (v * qJ p * qConj v) / (Real.sqrt 2 : ℂ) ∧
      (vSU * w2SU * vSU⁻¹).β = qBeta p (v * qJ p * qConj v) / (Real.sqrt 2 : ℂ) := by
    have h1 := w2SU_mul_qToSU (qConj v) (by simpa [qNorm, qConj] using hvn1)
    have h2 := su11_mul_div_sqrt2 v (qJ p * qConj v) hvn1 _ h1.1 h1.2
    have hrew : vSU * w2SU * vSU⁻¹ =
        qToSU p v hvn1 * (w2SU * qToSU p (qConj v) (by simpa [qNorm, qConj] using hvn1)) := by
      rw [hvSU_def, qToSU_inv_eq_conj, mul_assoc]
    rw [hrew]; simpa [mul_assoc] using h2
  have hM_eq_conj : M = vSU * w2SU * vSU⁻¹ ∨ M = SU11.negOne * (vSU * w2SU * vSU⁻¹) := by
    rcases hv_conj with hpos | hneg
    · left
      have hxq : v * qJ p * qConj v = x := by rw [hpos, mul_assoc, hv_inv, mul_one]
      apply SU11.ext <;> [rw [hM_pair.1, hRHS_pair.1, hxq]; rw [hM_pair.2, hRHS_pair.2, hxq]]
    · right
      have hxq : v * qJ p * qConj v = -x := by rw [hneg, mul_assoc, hv_inv, mul_one]
      rw [SU11.negOne_mul]
      apply SU11.ext
      · dsimp only; rw [hM_pair.1, hRHS_pair.1, hxq]; simp [qAlpha]; ring
      · dsimp only; rw [hM_pair.2, hRHS_pair.2, hxq]; simp [qBeta]; ring
  have hM_fix_v0 : Disk.actSU M (Disk.actSU vSU Disk.zero) = Disk.actSU vSU Disk.zero := by
    have hconj_fix : Disk.actSU (vSU * w2SU * vSU⁻¹) (Disk.actSU vSU Disk.zero) = Disk.actSU vSU Disk.zero := by
      rw [← Disk.actSU_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, Disk.actSU_mul, actSU_w2SU]
      simp [Disk.neg, Disk.zero]
    rcases hM_eq_conj with h | h
    · rw [h]; exact hconj_fix
    · rw [h, Disk.actSU_mul, hconj_fix, Disk.actSU_negOne]
  obtain ⟨_, _, hM_uniq⟩ := su11_re_zero_exists_unique_fix M hM_re
  have hz_eq : z = Disk.actSU vSU Disk.zero := (hM_uniq z hM_fix).trans (hM_uniq _ hM_fix_v0).symm
  refine ⟨QuotientGroup.mk vSU⁻¹, ⟨vSU⁻¹, (gammaSU p hmod).inv_mem hvSU_mem, rfl⟩, ?_⟩
  change Disk.actSU vSU⁻¹ z = Disk.zero
  rw [hz_eq, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]

private lemma gammaPSU_w2_case2 {p : ℕ} (hmod : p % 24 = 13)
    (r s : ℤ) (u0 x1 q1 q v x : QAlg p)
    (hu0_eq : u0 = qOfInt p (r - s) (2 * s) 0 0) (hu0_norm : qNorm p u0 = -1)
    (hx1_eq : x1 = -(u0 * qJ p * qConj u0))
    (hq1_norm : qNorm p q1 = 1) (hq1_mul : qJ p * q1 = x1)
    (hqn : qNorm p q = 1) (hx : x = qJ p * q)
    (hvO : ∃ v0 v1 v2 v3 : ℤ, v = qOfInt p v0 v1 v2 v3) (hvn_neg1 : qNorm p v = -1)
    (hv_conj : v * qJ p = x * v ∨ v * qJ p = -x * v)
    (M1 M : SU11) (hM1_def : M1 = w2SU * qToSU p q1 hq1_norm)
    (hM_def : M = w2SU * qToSU p q hqn) (hM_re : M.α.re = 0)
    (z1 z : Disk) (hz1_fix : Disk.actSU M1 z1 = z1) (hM_fix : Disk.actSU M z = z) :
    ∃ g ∈ gammaPSU p hmod, Disk.act g z = z1 := by
  obtain ⟨v0, v1, v2, v3, hv_eq⟩ := hvO
  obtain ⟨γ, hγ_def⟩ : ∃ γ : QAlg p, γ = -(v * qConj u0) := ⟨_, rfl⟩
  have hγ_norm : qNorm p γ = 1 := by
    have hneg : ∀ a : QAlg p, qNorm p (-a) = qNorm p a := fun a => by simp [qNorm]
    rw [hγ_def, hneg, qNorm_mul, hvn_neg1]
    have hc : qNorm p (qConj u0) = -1 := by simpa [qNorm, qConj] using hu0_norm
    rw [hc]; norm_num
  have hγO : ∃ d0 d1 d2 d3 : ℤ, γ = qOfInt p d0 d1 d2 d3 := by
    have hc : qConj u0 = qOfInt p (r + s) (-2 * s) 0 0 := by
      rw [hu0_eq, qConj_qOfInt]; congr 1 <;> ring
    obtain ⟨d0, d1, d2, d3, hd⟩ := qOfInt_mul hmod v0 v1 v2 v3 (r + s) (-2 * s) 0 0
    refine ⟨-d0, -d1, -d2, -d3, ?_⟩
    rw [hγ_def, hv_eq, hc, hd]
    ext <;> simp [qOfInt] <;> ring
  obtain ⟨γSU, hγSU_def⟩ : ∃ γSU : SU11, γSU = qToSU p γ hγ_norm := ⟨_, rfl⟩
  have hγSU_mem : γSU ∈ gammaSU p hmod := by
    obtain ⟨d0, d1, d2, d3, hd⟩ := hγO
    exact ⟨d0, d1, d2, d3, hd ▸ hγ_norm, by rw [hγSU_def]; apply SU11.ext <;> simp [qToSU, hd]⟩
  have hu0_inv : qConj u0 * u0 = -1 := by rw [qConj_mul_q, hu0_norm]; ext <;> simp
  have hγ_inv : γ * qConj γ = 1 := by rw [q_mul_qConj, hγ_norm]; ext <;> simp
  have hγ_conj_x1 : γ * x1 * qConj γ = x ∨ γ * x1 * qConj γ = -x := by
    have h1 : γ * x1 = -(v * qJ p * qConj u0) := by
      rw [hγ_def, hx1_eq]
      calc (-(v * qConj u0)) * (-(u0 * qJ p * qConj u0))
          = v * (qConj u0 * u0) * qJ p * qConj u0 := by simp [mul_assoc]
        _ = v * (-1 : QAlg p) * qJ p * qConj u0 := by rw [hu0_inv]
        _ = -(v * qJ p * qConj u0) := by simp [mul_assoc]
    rcases hv_conj with hpos | hneg
    · left
      calc γ * x1 * qConj γ = -(v * qJ p * qConj u0) * qConj γ := by rw [h1]
        _ = -(x * v * qConj u0) * qConj γ := by rw [hpos]
        _ = x * (-(v * qConj u0)) * qConj γ := by simp [mul_assoc]
        _ = x * (γ * qConj γ) := by rw [← hγ_def, mul_assoc]
        _ = x := by rw [hγ_inv, mul_one]
    · right
      calc γ * x1 * qConj γ = -(v * qJ p * qConj u0) * qConj γ := by rw [h1]
        _ = -(-x * v * qConj u0) * qConj γ := by rw [hneg]
        _ = -x * (-(v * qConj u0)) * qConj γ := by simp [mul_assoc]
        _ = -x * (γ * qConj γ) := by rw [← hγ_def, mul_assoc]
        _ = -x := by rw [hγ_inv, mul_one]
  have hM_pair : M.α = qAlpha x / (Real.sqrt 2 : ℂ) ∧ M.β = qBeta p x / (Real.sqrt 2 : ℂ) := by
    rw [hM_def, hx]; exact w2SU_mul_qToSU q hqn
  have hRHS_pair : (γSU * M1 * γSU⁻¹).α = qAlpha (γ * x1 * qConj γ) / (Real.sqrt 2 : ℂ) ∧
      (γSU * M1 * γSU⁻¹).β = qBeta p (γ * x1 * qConj γ) / (Real.sqrt 2 : ℂ) := by
    have hM1_pair : M1.α = qAlpha x1 / (Real.sqrt 2 : ℂ) ∧ M1.β = qBeta p x1 / (Real.sqrt 2 : ℂ) := by
      rw [hM1_def, ← hq1_mul]; exact w2SU_mul_qToSU q1 hq1_norm
    have h1 := su11_div_sqrt2_mul x1 (qConj γ) (by simpa [qNorm, qConj] using hγ_norm) M1 hM1_pair.1 hM1_pair.2
    have h2 := su11_mul_div_sqrt2 γ (x1 * qConj γ) hγ_norm _ h1.1 h1.2
    have hrew : γSU * M1 * γSU⁻¹ =
        qToSU p γ hγ_norm * (M1 * qToSU p (qConj γ) (by simpa [qNorm, qConj] using hγ_norm)) := by
      rw [hγSU_def, qToSU_inv_eq_conj, mul_assoc]
    rw [hrew]; simpa [mul_assoc] using h2
  have hM_eq_conj : M = γSU * M1 * γSU⁻¹ ∨ M = SU11.negOne * (γSU * M1 * γSU⁻¹) := by
    rcases hγ_conj_x1 with hpos | hneg
    · left; apply SU11.ext <;> [rw [hM_pair.1, hRHS_pair.1, hpos]; rw [hM_pair.2, hRHS_pair.2, hpos]]
    · right
      rw [SU11.negOne_mul]
      apply SU11.ext
      · dsimp only; rw [hM_pair.1, hRHS_pair.1, hneg]; simp [qAlpha]; ring
      · dsimp only; rw [hM_pair.2, hRHS_pair.2, hneg]; simp [qBeta]; ring
  have hM_fix_γz1 : Disk.actSU M (Disk.actSU γSU z1) = Disk.actSU γSU z1 := by
    have hconj_fix : Disk.actSU (γSU * M1 * γSU⁻¹) (Disk.actSU γSU z1) = Disk.actSU γSU z1 := by
      rw [← Disk.actSU_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, Disk.actSU_mul, hz1_fix]
    rcases hM_eq_conj with h | h
    · rw [h]; exact hconj_fix
    · rw [h, Disk.actSU_mul, hconj_fix, Disk.actSU_negOne]
  obtain ⟨_, _, hM_uniq⟩ := su11_re_zero_exists_unique_fix M hM_re
  have hz_eq : z = Disk.actSU γSU z1 := (hM_uniq z hM_fix).trans (hM_uniq _ hM_fix_γz1).symm
  refine ⟨QuotientGroup.mk γSU⁻¹, ⟨γSU⁻¹, (gammaSU p hmod).inv_mem hγSU_mem, rfl⟩, ?_⟩
  change Disk.actSU γSU⁻¹ z = z1
  rw [hz_eq, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]

private theorem gammaPSU_w2_fixed_points {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (htf : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g) :
    ∃ z₁ : Disk,
      (∃ g ∈ gammaPSU p hmod, Disk.act g z₁ = Disk.neg z₁) ∧
      (∀ g ∈ gammaPSU p hmod, Disk.act g z₁ ≠ Disk.zero) ∧
      (∀ z : Disk, (∃ g ∈ gammaPSU p hmod, Disk.act g z = Disk.neg z) →
        (∃ g ∈ gammaPSU p hmod, Disk.act g z = Disk.zero) ∨
        (∃ g ∈ gammaPSU p hmod, Disk.act g z = z₁)) := by
  obtain ⟨r, s, hrs⟩ := neg_pell_exists hp hmod
  obtain ⟨u0, hu0_eq⟩ : ∃ u0 : QAlg p, u0 = qOfInt p (r - s) (2 * s) 0 0 := ⟨_, rfl⟩
  have hu0_val : u0 = ⟨(r : ℚ), (s : ℚ), 0, 0⟩ := by rw [hu0_eq]; ext <;> simp [qOfInt] <;> ring
  have hu0_norm : qNorm p u0 = -1 := by
    rw [hu0_val]; simp only [qNorm]
    have : (r : ℚ) ^ 2 - (p : ℚ) * (s : ℚ) ^ 2 = -1 := by exact_mod_cast hrs
    linarith
  obtain ⟨x1, hx1_eq⟩ : ∃ x1 : QAlg p, x1 = -(u0 * qJ p * qConj u0) := ⟨_, rfl⟩
  have hx1_norm : qNorm p x1 = 2 := by
    have hneg : ∀ q : QAlg p, qNorm p (-q) = qNorm p q := fun q => by simp [qNorm]
    rw [hx1_eq, hneg, qNorm_mul, qNorm_mul, hu0_norm]
    have hc : qNorm p (qConj u0) = -1 := by simpa [qNorm, qConj] using hu0_norm
    have hj : qNorm p (qJ p) = 2 := by simp [qNorm, qJ]
    rw [hc, hj]; norm_num
  obtain ⟨q1, hq1_def⟩ : ∃ q1 : QAlg p, q1 = -(qConj u0 * qConj u0) := ⟨_, rfl⟩
  have hq1_mul : qJ p * q1 = x1 := by rw [hq1_def, hx1_eq]; ext <;> simp [hu0_val, qJ, qConj] <;> ring
  have hq1_norm : qNorm p q1 = 1 := by
    have h1 : qNorm p (qJ p) * qNorm p q1 = qNorm p x1 := by rw [← qNorm_mul, hq1_mul]
    have hj : qNorm p (qJ p) = 2 := by simp [qNorm, qJ]
    rw [hj, hx1_norm] at h1; linarith
  have hq1O : ∃ c0 c1 c2 c3 : ℤ, q1 = qOfInt p c0 c1 c2 c3 := by
    have hc : qConj u0 = qOfInt p (r + s) (-2 * s) 0 0 := by
      rw [hu0_eq, qConj_qOfInt]; congr 1 <;> ring
    obtain ⟨b0, b1, b2, b3, hb⟩ := qOfInt_mul hmod (r + s) (-2 * s) 0 0 (r + s) (-2 * s) 0 0
    refine ⟨-b0, -b1, -b2, -b3, ?_⟩
    rw [hq1_def, hc, hb]; ext <;> simp [qOfInt] <;> ring
  obtain ⟨g1SU, hg1_eq⟩ : ∃ g1SU : SU11, g1SU = qToSU p q1 hq1_norm := ⟨_, rfl⟩
  have hg1SU : g1SU ∈ gammaSU p hmod := by
    obtain ⟨c0, c1, c2, c3, h⟩ := hq1O
    exact ⟨c0, c1, c2, c3, h ▸ hq1_norm, by rw [hg1_eq]; apply SU11.ext <;> simp [qToSU, h]⟩
  obtain ⟨M1, hM1_def⟩ : ∃ M1 : SU11, M1 = w2SU * g1SU := ⟨_, rfl⟩
  have hM1_re : M1.α.re = 0 := by
    have hq1_imJ : q1.imJ = 0 := by rw [hq1_def]; simp [hu0_val, qConj]
    rw [hM1_def, hg1_eq]; simp [w2SU, qToSU, qAlpha, hq1_imJ]
  obtain ⟨z1, hz1_fix, _⟩ := su11_re_zero_exists_unique_fix M1 hM1_re
  have hz1_w2 : Disk.act (QuotientGroup.mk g1SU) z1 = Disk.neg z1 := by
    have h1 : Disk.actSU w2SU (Disk.actSU g1SU z1) = z1 := by rw [← Disk.actSU_mul, ← hM1_def]; exact hz1_fix
    rw [actSU_w2SU] at h1
    change Disk.actSU g1SU z1 = Disk.neg z1
    calc Disk.actSU g1SU z1 = Disk.neg (Disk.neg (Disk.actSU g1SU z1)) := (Disk.neg_neg _).symm
      _ = Disk.neg z1 := by rw [h1]
  refine ⟨z1, ⟨QuotientGroup.mk g1SU, ⟨g1SU, hg1SU, QuotientGroup.mk'_apply SU11.signSubgroup g1SU⟩, hz1_w2⟩,
    gammaPSU_w2_not_orbit_zero hp hmod htf r s hrs u0 x1 q1 hu0_eq hx1_eq hq1_norm hq1_mul g1SU hg1_eq hg1SU z1 (hM1_def ▸ hz1_fix), ?_⟩
  rintro z ⟨g, ⟨u, hu_mem, rfl⟩, hz_neg⟩
  rcases hu_mem with ⟨c0, c1, c2, c3, hqn, hu_def⟩
  have hu_mem' : u ∈ gammaSU p hmod := ⟨c0, c1, c2, c3, hqn, hu_def⟩
  obtain ⟨q, hq_def⟩ : ∃ q : QAlg p, q = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
  have hqn' : qNorm p q = 1 := hq_def ▸ hqn
  have hu_def' : u = qToSU p q hqn' := by rw [hu_def]; apply SU11.ext <;> simp [qToSU, hq_def]
  obtain ⟨M, hM_def⟩ : ∃ M : SU11, M = w2SU * u := ⟨_, rfl⟩
  have hM_fix : Disk.actSU M z = z := by
    have hz_neg' : Disk.actSU u z = Disk.neg z := by
      rw [QuotientGroup.mk'_apply, Disk.act_mk] at hz_neg
      exact hz_neg
    rw [hM_def, Disk.actSU_mul, hz_neg', actSU_w2SU, Disk.neg_neg]
  have hM_not_sign : M ∉ SU11.signSubgroup := by
    intro hmem
    have hu_eq : u = w2SU⁻¹ * M := by rw [hM_def, ← mul_assoc, inv_mul_cancel, one_mul]
    have hu2 : u ^ 2 ∈ SU11.signSubgroup := by
      rw [sq, hu_eq, w2SU_inv]
      rcases hmem with h | h
      · rw [h, mul_one]
        have : SU11.negOne * w2SU * (SU11.negOne * w2SU) = SU11.negOne := by
          calc SU11.negOne * w2SU * (SU11.negOne * w2SU)
              = (SU11.negOne * SU11.negOne) * (w2SU * w2SU) := by
                rw [mul_assoc, ← mul_assoc w2SU SU11.negOne, ← negOne_comm, mul_assoc, mul_assoc]
            _ = SU11.negOne := by rw [SU11.negOne_sq, one_mul, w2SU_sq]
        rw [this]; exact Or.inr rfl
      · rw [h]
        have hstep : SU11.negOne * w2SU * SU11.negOne = w2SU := by
          rw [mul_assoc, ← negOne_comm, ← mul_assoc, SU11.negOne_sq, one_mul]
        rw [hstep, w2SU_sq]; exact Or.inr rfl
    have hu_ne1 : (QuotientGroup.mk u : PSU11) ≠ 1 := by
      intro h1
      rw [QuotientGroup.eq_one_iff] at h1
      have hw2_sign : w2SU ∈ SU11.signSubgroup := by
        have : w2SU = M * u⁻¹ := by rw [hM_def, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]
        exact SU11.signSubgroup.mul_mem hmem (SU11.signSubgroup.inv_mem h1)
      rcases hw2_sign with h | h
      · have := congrArg (fun x : SU11 => x.α.im) h; simp [w2SU] at this
      · have := congrArg (fun x : SU11 => x.α.im) h; simp [w2SU, SU11.negOne] at this
    have hfinord : IsOfFinOrder (QuotientGroup.mk u : PSU11) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨2, by norm_num, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hu2⟩
    exact htf _ ⟨u, hu_mem', QuotientGroup.mk'_apply SU11.signSubgroup u⟩ hu_ne1 hfinord
  have hM_sq : M * M ∈ SU11.signSubgroup := by
    have hM2_eq : M * M = SU11.negOne * (SU11.conjW2SU u * u) := by
      calc M * M = (w2SU * u * w2SU⁻¹) * (w2SU * w2SU) * u := by
            rw [hM_def]; simp only [mul_assoc, inv_mul_cancel_left]
        _ = SU11.conjW2SU u * SU11.negOne * u := by rw [w2SU_conj, w2SU_sq]
        _ = SU11.negOne * (SU11.conjW2SU u * u) := by rw [← negOne_comm, mul_assoc]
    have hM2_fix : Disk.actSU (M * M) z = z := by rw [Disk.actSU_mul, hM_fix, hM_fix]
    have hmem : QuotientGroup.mk (M * M) ∈ gammaPSU p hmod := by
      refine ⟨SU11.conjW2SU u * u,
        (gammaSU p hmod).mul_mem (gammaSU_conjW2 hmod hu_mem') hu_mem', ?_⟩
      rw [QuotientGroup.mk'_apply, hM2_eq, QuotientGroup.eq]
      have hdiff : (SU11.conjW2SU u * u)⁻¹ * (SU11.negOne * (SU11.conjW2SU u * u)) = SU11.negOne := by
        rw [negOne_comm, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hdiff]; exact Or.inr rfl
    exact (QuotientGroup.eq_one_iff (M * M)).mp
      (gammaPSU_free_action hp hmod htf hmem (by rw [Disk.act_mk]; exact hM2_fix))
  have hM_re : M.α.re = 0 := su11_involution_re_zero hM_sq hM_not_sign
  have hM_eq_q : M = w2SU * qToSU p q hqn' := by rw [hM_def, hu_def']
  obtain ⟨x, hx_def⟩ : ∃ x : QAlg p, x = qJ p * q := ⟨_, rfl⟩
  have hxO : ∃ d0 d1 d2 d3 : ℤ, x = qOfInt p d0 d1 d2 d3 := by
    rw [hx_def, hq_def, qJ_mem_O p]; exact qOfInt_mul hmod 0 0 1 0 c0 c1 c2 c3
  have hx_re : x.re = 0 := by
    have hMre' : -(Real.sqrt 2) * (q.imJ : ℝ) = 0 := by
      rw [hM_eq_q] at hM_re; simpa [w2SU, qToSU, qAlpha] using hM_re
    have hqJ0 : (q.imJ : ℝ) = 0 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hqJ0Q : q.imJ = 0 := by exact_mod_cast hqJ0
    rw [hx_def]; simp [qJ, hqJ0Q]
  have hx_norm : qNorm p x = 2 := by
    rw [hx_def, qNorm_mul, hqn', mul_one]; simp [qNorm, qJ]
  obtain ⟨v, hvO, hvn, hv_conj⟩ := exists_unit_conj_qJ_of_sq_neg_two hp hmod x hxO hx_re hx_norm
  rcases hvn with hvn1 | hvn_neg1
  · exact Or.inl (gammaPSU_w2_case1 hmod q v x hqn' hx_def hvO hvn1 hv_conj M hM_eq_q hM_re z hM_fix)
  · exact Or.inr (gammaPSU_w2_case2 hmod r s u0 x1 q1 q v x hu0_eq hu0_norm hx1_eq hq1_norm hq1_mul
      hqn' hx_def hvO hvn_neg1 hv_conj M1 M (hM1_def.trans (by rw [hg1_eq])) hM_eq_q hM_re z1 z hz1_fix hM_fix)


/-! #### Isomorphisms `projectiveNormOne ℚ e O ≃* gammaPSU ≃* gammaPSL2C` and final assembly -/

private def suToMatRaw (g : SU11) : RealMatrix :=
  !![g.α.re + g.β.re, (g.α.im - g.β.im) / Real.sqrt 2;
     -Real.sqrt 2 * (g.α.im + g.β.im), g.α.re - g.β.re]

private lemma suToMatRaw_one : suToMatRaw 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suToMatRaw]

private lemma suToMatRaw_negOne : suToMatRaw SU11.negOne = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suToMatRaw, SU11.negOne]

private lemma suToMatRaw_mul (g h : SU11) :
    suToMatRaw (g * h) = suToMatRaw g * suToMatRaw h := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [suToMatRaw, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hs2]
    try (ring_nf; try (rw [hsq2]; ring))

private lemma suToMatRaw_det (g : SU11) : (suToMatRaw g).det = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdet : g.α.re * g.α.re + g.α.im * g.α.im - (g.β.re * g.β.re + g.β.im * g.β.im) = 1 := by
    simpa [Complex.normSq_apply] using g.det_eq
  rw [Matrix.det_fin_two]
  simp only [suToMatRaw, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hs2]
  linarith

private def suToMat : SU11 →* RealMatrixˣ where
  toFun g := ⟨suToMatRaw g, suToMatRaw g⁻¹,
    by rw [← suToMatRaw_mul, mul_inv_cancel, suToMatRaw_one],
    by rw [← suToMatRaw_mul, inv_mul_cancel, suToMatRaw_one]⟩
  map_one' := Units.ext suToMatRaw_one
  map_mul' g h := Units.ext (suToMatRaw_mul g h)

private lemma suToMat_mem_center_iff (g : SU11) :
    suToMat g ∈ Subgroup.center RealMatrixˣ ↔ g ∈ SU11.signSubgroup := by
  constructor
  · intro hcent
    let Smat : RealMatrix := !![0, 1; 1, 0]
    have hSsq : Smat * Smat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_two]
    let S : RealMatrixˣ := ⟨Smat, Smat, hSsq, hSsq⟩
    let Dmat : RealMatrix := !![1, 0; 0, -1]
    have hDsq : Dmat * Dmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dmat, Matrix.mul_apply, Fin.sum_univ_two]
    let D : RealMatrixˣ := ⟨Dmat, Dmat, hDsq, hDsq⟩
    have hS : (S * suToMat g : RealMatrixˣ) = suToMat g * S :=
      Subgroup.mem_center_iff.mp hcent S
    have hD : (D * suToMat g : RealMatrixˣ) = suToMat g * D :=
      Subgroup.mem_center_iff.mp hcent D
    have hD01 : ((D * suToMat g : RealMatrixˣ) : RealMatrix) 0 1 =
        ((suToMat g * D : RealMatrixˣ) : RealMatrix) 0 1 := by rw [hD]
    have hD10 : ((D * suToMat g : RealMatrixˣ) : RealMatrix) 1 0 =
        ((suToMat g * D : RealMatrixˣ) : RealMatrix) 1 0 := by rw [hD]
    have hS01 : ((S * suToMat g : RealMatrixˣ) : RealMatrix) 0 1 =
        ((suToMat g * S : RealMatrixˣ) : RealMatrix) 0 1 := by rw [hS]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, suToMat, suToMatRaw,
      D, Dmat, S, Smat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hD01 hD10 hS01
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsub : g.α.im - g.β.im = 0 := by
      have : (g.α.im - g.β.im) / Real.sqrt 2 = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right hs2
    have hadd : g.α.im + g.β.im = 0 := by
      have : Real.sqrt 2 * (g.α.im + g.β.im) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hs2
    have hαim : g.α.im = 0 := by linarith
    have hβim : g.β.im = 0 := by linarith
    have hβre : g.β.re = 0 := by linarith
    have hβ0 : g.β = 0 := Complex.ext hβre hβim
    have hαre2 : g.α.re ^ 2 = 1 := by
      have hd := g.det_eq
      rw [hβ0, Complex.normSq_zero, sub_zero, Complex.normSq_apply, hαim] at hd
      nlinarith
    rcases sq_eq_one_iff.mp hαre2 with hr | hr
    · left; apply SU11.ext
      · exact Complex.ext hr hαim
      · exact hβ0
    · right; apply SU11.ext
      · exact Complex.ext (by simp [SU11.negOne, hr]) (by simp [SU11.negOne, hαim])
      · exact hβ0
  · rintro (rfl | rfl)
    · rw [map_one]; exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro X
      apply Units.ext
      change (X : RealMatrix) * suToMatRaw SU11.negOne = suToMatRaw SU11.negOne * (X : RealMatrix)
      rw [suToMatRaw_negOne, mul_neg, neg_mul, mul_one, one_mul]

private def psuToPGL : PSU11 →* RealMatrixˣ ⧸ Subgroup.center RealMatrixˣ :=
  QuotientGroup.map SU11.signSubgroup (Subgroup.center RealMatrixˣ) suToMat
    (fun g hg => (suToMat_mem_center_iff g).mpr hg)

private lemma psuToPGL_injective : Function.Injective psuToPGL := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with | H g =>
  change QuotientGroup.mk (suToMat g) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx ⊢
  exact (suToMat_mem_center_iff g).mp hx

private lemma suToMatRaw_qToSU {p : ℕ} (q : QAlg p) (hq : qNorm p q = 1) :
    suToMatRaw (qToSU p q hq) =
      !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
         -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p] := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [suToMatRaw, qToSU, qAlpha, qBeta]
    try field_simp [hs2]
    try (ring_nf; try (rw [hsq2]; ring))

private lemma mat_det_eq_qNorm {p : ℕ} (q : QAlg p) :
    (!![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
       -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]).det =
      (qNorm p q : ℝ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, qNorm]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

private lemma negOne_mem_gammaSU {p : ℕ} (hmod : p % 24 = 13) :
    SU11.negOne ∈ gammaSU p hmod := by
  refine ⟨-1, 0, 0, 0, by simp [qNorm, qOfInt], ?_⟩
  apply SU11.ext <;> simp [qToSU, qAlpha, qBeta, qOfInt, SU11.negOne]

private def projectiveNormOne_equiv_gammaPSU {p : ℕ} (hmod : p % 24 = 13)
    (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
    (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)))
    (he : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      e ((1 : ℝ) ⊗ₜ[ℚ] q) =
        !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
           -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p])
    (hO : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
        q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) :
    projectiveNormOne ℚ e O ≃* gammaPSU p hmod := by
  let intoMatrices : O →+* RealMatrix :=
    e.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.includeRight :
        QuaternionAt ℚ ((p : ℚ), -2) →ₐ[ℚ] ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)).toRingHom.comp
        O.val.toRingHom)
  have hmap : ∀ g ∈ gammaPSU p hmod, psuToPGL g ∈ projectiveNormOne ℚ e O := by
    rintro g ⟨u, ⟨c0, c1, c2, c3, hq, rfl⟩, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q : QAlg p, q = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
    have hq' : qNorm p q = 1 := hq_def ▸ hq
    have hqO : q ∈ O := (hO q).mpr ⟨c0, c1, c2, c3, hq_def⟩
    have hqcO : qConj q ∈ O := (hO (qConj q)).mpr
      ⟨c0 + c1, -c1, -c2, -c3, by rw [hq_def]; exact qConj_qOfInt p c0 c1 c2 c3⟩
    have hq_mul : q * qConj q = 1 := by rw [q_mul_qConj, hq']; ext <;> simp
    have hqc_mul : qConj q * q = 1 := by rw [qConj_mul_q, hq']; ext <;> simp
    let uO : Oˣ := ⟨⟨q, hqO⟩, ⟨qConj q, hqcO⟩, Subtype.ext hq_mul, Subtype.ext hqc_mul⟩
    have hUeq : Units.map intoMatrices.toMonoidHom uO = suToMat (qToSU p q hq') := by
      apply Units.ext
      change e ((1 : ℝ) ⊗ₜ[ℚ] q) = suToMatRaw (qToSU p q hq')
      rw [he q, suToMatRaw_qToSU q hq']
    have hqSU_eq : qToSU p (qOfInt p c0 c1 c2 c3) hq = qToSU p q hq' := by
      apply SU11.ext <;> simp [qToSU, hq_def]
    refine ⟨suToMat (qToSU p q hq'), ⟨⟨uO, hUeq⟩, ?_⟩, ?_⟩
    · show suToMat (qToSU p q hq') ∈ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).ker
      rw [MonoidHom.mem_ker]
      apply Units.ext
      exact suToMatRaw_det (qToSU p q hq')
    · change QuotientGroup.mk (suToMat (qToSU p q hq')) =
        QuotientGroup.mk (suToMat (qToSU p (qOfInt p c0 c1 c2 c3) hq))
      rw [hqSU_eq]
  let φ : gammaPSU p hmod →* projectiveNormOne ℚ e O :=
    { toFun := fun g => ⟨psuToPGL g.1, hmap g.1 g.2⟩
      map_one' := Subtype.ext (map_one psuToPGL)
      map_mul' := fun a b => Subtype.ext (map_mul psuToPGL a.1 b.1) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      exact Subtype.ext (psuToPGL_injective (congrArg Subtype.val hab))
    · rintro ⟨x, U, ⟨⟨uO, rfl⟩, hdet⟩, rfl⟩
      set q : QAlg p := (uO : O).val
      have hqO : q ∈ O := (uO : O).2
      obtain ⟨c0, c1, c2, c3, hqc⟩ := (hO q).mp hqO
      change q = qOfInt p c0 c1 c2 c3 at hqc
      have hdet1 : (e ((1 : ℝ) ⊗ₜ[ℚ] q)).det = 1 := by
        have h1 : (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ))
            (Units.map intoMatrices.toMonoidHom uO) = 1 := MonoidHom.mem_ker.mp hdet
        exact congrArg Units.val h1
      have hqnR : (qNorm p q : ℝ) = 1 := by
        rw [← mat_det_eq_qNorm q, ← he q]; exact hdet1
      have hqn : qNorm p q = 1 := by exact_mod_cast hqnR
      have hqn' : qNorm p (qOfInt p c0 c1 c2 c3) = 1 := hqc ▸ hqn
      let u : SU11 := qToSU p (qOfInt p c0 c1 c2 c3) hqn'
      refine ⟨⟨QuotientGroup.mk u, ⟨u, ⟨c0, c1, c2, c3, hqn', rfl⟩,
        QuotientGroup.mk'_apply SU11.signSubgroup u⟩⟩, ?_⟩
      apply Subtype.ext
      change QuotientGroup.mk (suToMat u) = QuotientGroup.mk (Units.map intoMatrices.toMonoidHom uO)
      congr 1
      apply Units.ext
      change suToMatRaw u = e ((1 : ℝ) ⊗ₜ[ℚ] q)
      rw [suToMatRaw_qToSU, ← hqc, he q]
  exact (MulEquiv.ofBijective φ hbij).symm

abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev PSL2C := SL2C ⧸ Subgroup.center SL2C

private def suToSL2C : SU11 →* SL2C where
  toFun g := ⟨!![g.α, g.β; star g.β, star g.α], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : g.α * star g.α = (Complex.normSq g.α : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have h2 : g.β * star g.β = (Complex.normSq g.β : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    rw [h1, h2, ← Complex.ofReal_sub, g.det_eq]; simp⟩
  map_one' := by
    apply Subtype.ext; ext i j
    change !![(1 : SU11).α, (1 : SU11).β; star (1 : SU11).β, star (1 : SU11).α] i j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    apply Subtype.ext; ext i j
    change !![(g * h).α, (g * h).β; star (g * h).β, star (g * h).α] i j =
      (!![g.α, g.β; star g.β, star g.α] * !![h.α, h.β; star h.β, star h.α]) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] private lemma suToSL2C_00 (g : SU11) : (suToSL2C g).1 0 0 = g.α := rfl
@[simp] private lemma suToSL2C_01 (g : SU11) : (suToSL2C g).1 0 1 = g.β := rfl
@[simp] private lemma suToSL2C_10 (g : SU11) : (suToSL2C g).1 1 0 = star g.β := rfl
@[simp] private lemma suToSL2C_11 (g : SU11) : (suToSL2C g).1 1 1 = star g.α := rfl

private lemma sl2c_mem_center_iff (C : SL2C) :
    C ∈ Subgroup.center SL2C ↔ C = 1 ∨ C = suToSL2C SU11.negOne := by
  constructor
  · intro hcent
    let E1 : SL2C := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩
    let E2 : SL2C := ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two]⟩
    have h1 : E1 * C = C * E1 := Subgroup.mem_center_iff.mp hcent E1
    have h2 : E2 * C = C * E2 := Subgroup.mem_center_iff.mp hcent E2
    have h100 : (E1.1 * C.1) 0 0 = (C.1 * E1.1) 0 0 := congrArg (fun M : SL2C => M.1 0 0) h1
    have h101 : (E1.1 * C.1) 0 1 = (C.1 * E1.1) 0 1 := congrArg (fun M : SL2C => M.1 0 1) h1
    have h200 : (E2.1 * C.1) 0 0 = (C.1 * E2.1) 0 0 := congrArg (fun M : SL2C => M.1 0 0) h2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E1, E2, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul, mul_zero,
      add_zero] at h100 h101 h200
    have hc10 : C.1 1 0 = 0 := by
      have : C.1 0 0 + C.1 1 0 = C.1 0 0 + 0 := by simpa using h100
      exact add_left_cancel this
    have hc01 : C.1 0 1 = 0 := by
      have : C.1 0 0 + 0 = C.1 0 0 + C.1 0 1 := by simpa using h200
      exact (add_left_cancel this).symm
    have hc11 : C.1 1 1 = C.1 0 0 := by
      rw [hc01, zero_add, add_zero] at h101; exact h101
    have hdet : C.1 0 0 * C.1 0 0 = 1 := by
      have hd := C.2
      rw [Matrix.det_fin_two, hc10, hc01, hc11, mul_zero, sub_zero] at hd
      exact hd
    have hsq : C.1 0 0 ^ 2 = 1 := by rw [sq]; exact hdet
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · left; apply Subtype.ext; ext i j
      change C.1 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;> simp [h0, hc01, hc10, hc11]
    · right; apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [suToSL2C_00, suToSL2C_01, suToSL2C_10, suToSL2C_11, SU11.negOne, h0, hc01, hc10, hc11]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro X
      apply Subtype.ext; ext i j
      change (X.1 * (suToSL2C SU11.negOne).1) i j = ((suToSL2C SU11.negOne).1 * X.1) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, suToSL2C_00, suToSL2C_01, suToSL2C_10, suToSL2C_11,
          SU11.negOne]

private lemma suToSL2C_mem_center_iff (g : SU11) :
    suToSL2C g ∈ Subgroup.center SL2C ↔ g ∈ SU11.signSubgroup := by
  rw [sl2c_mem_center_iff]
  constructor
  · rintro (h | h)
    · left
      have h00 : g.α = 1 := by simpa [suToSL2C_00] using congrArg (fun M : SL2C => M.1 0 0) h
      have h01 : g.β = 0 := by simpa [suToSL2C_01] using congrArg (fun M : SL2C => M.1 0 1) h
      exact SU11.ext h00 h01
    · right
      have h00 : g.α = -1 := by
        simpa [suToSL2C_00, SU11.negOne] using congrArg (fun M : SL2C => M.1 0 0) h
      have h01 : g.β = 0 := by
        simpa [suToSL2C_01, SU11.negOne] using congrArg (fun M : SL2C => M.1 0 1) h
      exact SU11.ext h00 h01
  · rintro (rfl | rfl)
    · left; exact map_one suToSL2C
    · right; rfl

private def psuToPSL2C : PSU11 →* PSL2C :=
  QuotientGroup.map SU11.signSubgroup (Subgroup.center SL2C) suToSL2C
    (fun g hg => (suToSL2C_mem_center_iff g).mpr hg)

private lemma psuToPSL2C_injective : Function.Injective psuToPSL2C := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with | H g =>
  change QuotientGroup.mk (suToSL2C g) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx ⊢
  exact (suToSL2C_mem_center_iff g).mp hx

private def gammaPSL2C (p : ℕ) (hmod : p % 24 = 13) : Subgroup PSL2C :=
  (gammaPSU p hmod).map psuToPSL2C

private lemma mk_mem_gammaPSL2C_iff {p : ℕ} (hmod : p % 24 = 13) (u : SL2C) :
    QuotientGroup.mk u ∈ gammaPSL2C p hmod ↔ ∃ g ∈ gammaSU p hmod, u = suToSL2C g := by
  constructor
  · rintro ⟨x, ⟨g, hg, rfl⟩, hx⟩
    have hrel : (suToSL2C g)⁻¹ * u ∈ Subgroup.center SL2C := by
      apply QuotientGroup.eq.mp
      exact hx
    rcases (sl2c_mem_center_iff _).mp hrel with h1 | hneg
    · exact ⟨g, hg, (eq_of_inv_mul_eq_one h1).symm⟩
    · refine ⟨g * SU11.negOne, (gammaSU p hmod).mul_mem hg (negOne_mem_gammaSU hmod), ?_⟩
      rw [map_mul, ← hneg, ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨QuotientGroup.mk g, ⟨g, hg, QuotientGroup.mk'_apply SU11.signSubgroup g⟩, rfl⟩

private lemma sl2c_act_eq_actSU (g : SU11) (z : Disk) :
    ((suToSL2C g).1 0 0 * z.1 + (suToSL2C g).1 0 1) /
      ((suToSL2C g).1 1 0 * z.1 + (suToSL2C g).1 1 1) = (Disk.actSU g z).1 := rfl

end QuatArith

theorem h1_proof : OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.H1 := by
  intro p hp hmod e O he hO hord htf
  let e1 : projectiveNormOne ℚ e O ≃* gammaPSU p hmod :=
    projectiveNormOne_equiv_gammaPSU hmod e O he hO
  let e2Hom : gammaPSU p hmod →* gammaPSL2C p hmod :=
    { toFun := fun g => ⟨psuToPSL2C g.1, ⟨g.1, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one psuToPSL2C)
      map_mul' := fun a b => Subtype.ext (map_mul psuToPSL2C a.1 b.1) }
  let e2 : gammaPSU p hmod ≃* gammaPSL2C p hmod :=
    MulEquiv.ofBijective e2Hom
      ⟨fun a b hab => Subtype.ext (psuToPSL2C_injective (congrArg Subtype.val hab)),
       fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
  let eIso : projectiveNormOne ℚ e O ≃* gammaPSL2C p hmod := e1.trans e2
  have htfPSU : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g := by
    intro g hg hgne hfin
    let x : projectiveNormOne ℚ e O := e1.symm ⟨g, hg⟩
    have hxne : x ≠ 1 := by
      intro hx1
      have hgx : (⟨g, hg⟩ : gammaPSU p hmod) = 1 := by
        calc (⟨g, hg⟩ : gammaPSU p hmod) = e1 x := (e1.apply_symm_apply _).symm
          _ = e1 1 := congrArg e1 hx1
          _ = 1 := map_one e1
      exact hgne (congrArg Subtype.val hgx)
    have hxfin : IsOfFinOrder x := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      obtain ⟨n, hn, hgn⟩ := hfin
      refine ⟨n, hn, ?_⟩
      have hsub : (⟨g, hg⟩ : gammaPSU p hmod) ^ n = 1 := Subtype.ext (by simpa using hgn)
      calc x ^ n = e1.symm ((⟨g, hg⟩ : gammaPSU p hmod) ^ n) := (map_pow e1.symm _ n).symm
        _ = e1.symm 1 := by rw [hsub]
        _ = 1 := map_one e1.symm
    exact htf x hxne hxfin
  have htfPSL : ∀ g ∈ gammaPSL2C p hmod, g ≠ 1 → ¬ IsOfFinOrder g := by
    intro g hg hgne hfin
    let x : projectiveNormOne ℚ e O := eIso.symm ⟨g, hg⟩
    have hxne : x ≠ 1 := by
      intro hx1
      have hgx : (⟨g, hg⟩ : gammaPSL2C p hmod) = 1 := by
        calc (⟨g, hg⟩ : gammaPSL2C p hmod) = eIso x := (eIso.apply_symm_apply _).symm
          _ = eIso 1 := congrArg eIso hx1
          _ = 1 := map_one eIso
      exact hgne (congrArg Subtype.val hgx)
    have hxfin : IsOfFinOrder x := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      obtain ⟨n, hn, hgn⟩ := hfin
      refine ⟨n, hn, ?_⟩
      have hsub : (⟨g, hg⟩ : gammaPSL2C p hmod) ^ n = 1 := Subtype.ext (by simpa using hgn)
      calc x ^ n = eIso.symm ((⟨g, hg⟩ : gammaPSL2C p hmod) ^ n) := (map_pow eIso.symm _ n).symm
        _ = eIso.symm 1 := by rw [hsub]
        _ = 1 := map_one eIso.symm
    exact htf x hxne hxfin
  refine ⟨gammaPSL2C p hmod, ⟨eIso⟩, ?_, ?_, htfPSL, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨g, _, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
    exact ⟨rfl, rfl⟩
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
    refine ⟨suToSL2C (SU11.conjW2SU g),
      (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨SU11.conjW2SU g, gammaSU_conjW2 hmod hg, rfl⟩,
      rfl, rfl, ?_, rfl⟩
    change star (-g.β) = -(star g.β)
    exact star_neg g.β
  · intro M
    have hsub : { u : SL2C | QuotientGroup.mk u ∈ gammaPSL2C p hmod ∧ Complex.normSq (u.1 0 0) ≤ M } ⊆
        suToSL2C '' { g : SU11 | g ∈ gammaSU p hmod ∧ Complex.normSq g.α ≤ M } := by
      rintro u ⟨hu, hle⟩
      obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
      exact ⟨g, ⟨hg, hle⟩, rfl⟩
    exact ((gammaSU_discrete hp hmod M).image suToSL2C).subset hsub
  · obtain ⟨R, hR, hz⟩ := gammaSU_cocompact hp hmod
    refine ⟨R, hR, fun z hzn => ?_⟩
    obtain ⟨g, hg, hle⟩ := hz ⟨z, hzn⟩
    refine ⟨suToSL2C g, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨g, hg, rfl⟩, hle⟩
  · obtain ⟨z₁, ⟨g₁, ⟨u₁, hu₁, rfl⟩, hz₁_neg⟩, hz₁_ne0, hall⟩ :=
      gammaPSU_w2_fixed_points hp hmod htfPSU
    refine ⟨z₁.1, z₁.2, ?_, ?_, ?_⟩
    · refine ⟨suToSL2C u₁, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨u₁, hu₁, rfl⟩,
        congrArg Subtype.val hz₁_neg⟩
    · rintro ⟨u, hu, h0⟩
      obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
      exact hz₁_ne0 (QuotientGroup.mk g) ⟨g, hg, QuotientGroup.mk'_apply SU11.signSubgroup g⟩
        (Subtype.ext h0)
    · rintro z hzn ⟨u, hu, hneg⟩
      obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
      have hneg' : Disk.act (QuotientGroup.mk g) ⟨z, hzn⟩ = Disk.neg ⟨z, hzn⟩ :=
        Subtype.ext hneg
      rcases hall ⟨z, hzn⟩ ⟨QuotientGroup.mk g, ⟨g, hg, QuotientGroup.mk'_apply SU11.signSubgroup g⟩,
          hneg'⟩ with ⟨g0, ⟨u0, hu0, rfl⟩, h0⟩ | ⟨g0, ⟨u0, hu0, rfl⟩, h1⟩
      · left
        exact ⟨suToSL2C u0, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨u0, hu0, rfl⟩,
          congrArg Subtype.val h0⟩
      · right
        exact ⟨suToSL2C u0, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨u0, hu0, rfl⟩,
          congrArg Subtype.val h1⟩

end

end OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H1

theorem mo442186_sol_h221 : OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.H1 :=
  OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H1.h1_proof
end OMAWrapH221

section OMAWrapH222

-- Credit: @bigdegenenergy

/-!
Dirichlet polygon presentation of a torsion-free cocompact subgroup of `PSU(1, 1)` that is
symmetric under `z ↦ -z`.

* `polygon`: the extreme points of a finite symmetric planar set, in angular order (plane geometry
  of the polar dual of the Klein-model Dirichlet polygon).
* `pres`: side-pairing and vertex-cycle relations suffice, by descent on a generic height function.
* `mkAct`: transfer from `SL(2, ℂ)` to the hyperboloid model.
* `step`, `orb`, `reach`: vertex cycles; `final`: the antipodal fixed-point count.
-/

namespace OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H2
open Filter Topology

def dt (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re
def Kp (S : Finset ℂ) (z : ℂ) : Prop := ∀ p ∈ S, dt z p ≤ 1
def Sd (S : Finset ℂ) (p : ℂ) : Prop := p ∈ S ∧ ∃ z, dt z p = 1 ∧ ∀ q ∈ S, q ≠ p → dt z q < 1
def Fl (S : Finset ℂ) (p q z : ℂ) : Prop :=
  p ∈ S ∧ q ∈ S ∧ Kp S z ∧ dt z p = 1 ∧ dt z q = 1 ∧ 0 < cr p q ∧
    ∀ r ∈ S, dt z r = 1 → 0 ≤ cr p r ∧ 0 ≤ cr r q

theorem perturb (S : Finset ℂ) (z d p : ℂ) (hz : dt z p = 1) (hd : dt d p = 0)
    (h : ∀ q ∈ S, q ≠ p → dt z q < 1 ∨ (dt z q = 1 ∧ dt d q < 0)) :
    ∃ z', dt z' p = 1 ∧ ∀ q ∈ S, q ≠ p → dt z' q < 1 := by
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ q ∈ S, q ≠ p → dt z q + e * dt d q < 1 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    by_cases hqp : q = p
    · exact Eventually.of_forall fun e h => absurd hqp h
    rcases h q hq hqp with h1 | ⟨h1, h2⟩
    · have hc : Tendsto (fun e : ℝ => dt z q + e * dt d q) (𝓝[>] 0) (𝓝 (dt z q + 0 * dt d q)) := by
        apply Tendsto.mono_left _ nhdsWithin_le_nhds
        exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      have := hc.eventually (gt_mem_nhds (by linarith : dt z q + 0 * dt d q < 1))
      filter_upwards [this] with e he _ using he
    · filter_upwards [self_mem_nhdsWithin] with e he _
      have he' : (0:ℝ) < e := he
      nlinarith [mul_neg_of_pos_of_neg he' h2]
  obtain ⟨e, he⟩ := hev.exists
  refine ⟨z + e * d, ?_, fun q hq hqp => ?_⟩
  · simp only [dt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at *
    linear_combination hz + e * hd
  · have := he q hq hqp
    simp only [dt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at *
    linarith

theorem act_id (z r p : ℂ) (h1 : dt z r = 1) (h2 : dt z p = 1) :
    (z.re ^ 2 + z.im ^ 2) * cr r p = cr z p - cr z r := by
  simp only [dt, cr] at *
  linear_combination (z.re * p.im - z.im * p.re) * h1 - (z.re * r.im - z.im * r.re) * h2

theorem nz_of_act {z r : ℂ} (h1 : dt z r = 1) : 0 < z.re ^ 2 + z.im ^ 2 := by
  by_contra h
  have h2 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h3 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  simp [dt, h2, h3] at h1

theorem eq_of_cr {z r p : ℂ} (h1 : dt z r = 1) (h2 : dt z p = 1) (h : cr r p = 0) : r = p := by
  have h3 := act_id z r p h1 h2
  have h4 := nz_of_act h1
  rw [h, mul_zero] at h3
  have e1 : (z.re ^ 2 + z.im ^ 2) * (r.re - p.re) = 0 := by
    simp only [dt, cr] at *
    linear_combination z.re * h1 - z.re * h2 - z.im * h3
  have e2 : (z.re ^ 2 + z.im ^ 2) * (r.im - p.im) = 0 := by
    simp only [dt, cr] at *
    linear_combination z.im * h1 - z.im * h2 + z.re * h3
  apply Complex.ext
  · have := (mul_eq_zero.1 e1).resolve_left h4.ne'; linarith
  · have := (mul_eq_zero.1 e2).resolve_left h4.ne'; linarith

theorem ccwmost (S : Finset ℂ) (z p0 : ℂ) (hz : Kp S z) (hp0 : p0 ∈ S) (h0 : dt z p0 = 1) :
    ∃ p, Sd S p ∧ dt z p = 1 ∧ ∀ r ∈ S, dt z r = 1 → 0 ≤ cr r p := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (S.filter fun r => dt z r = 1) (fun r => cr z r)
    ⟨p0, by simp [hp0, h0]⟩
  rw [Finset.mem_filter] at hp
  have hn := nz_of_act h0
  have hc : ∀ r ∈ S, dt z r = 1 → 0 ≤ cr r p := by
    intro r hr h1
    have h2 := hmax r (by simp [hr, h1])
    have h3 := act_id z r p h1 hp.2
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hn h]
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2, hc⟩
  refine perturb S z ⟨-p.im, p.re⟩ p hp.2 (by simp [dt]; ring) ?_
  intro q hq hqp
  rcases (hz q hq).lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    have h1 := hc q hq h
    have h2 : cr q p ≠ 0 := fun h3 => hqp (eq_of_cr h hp.2 h3)
    have h3 : 0 < cr q p := lt_of_le_of_ne h1 (Ne.symm h2)
    simp only [dt, cr] at *
    linarith

theorem next_ex (S : Finset ℂ) (hb : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 < 1) (p : ℂ) (hp : Sd S p) :
    ∃ q z, Fl S p q z ∧ Sd S q := by
  classical
  obtain ⟨hpS, z0, h0, h1⟩ := hp
  have hp2 : 0 < p.re ^ 2 + p.im ^ 2 := by
    by_contra h
    have h2 : p.re = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.im]
    have h3 : p.im = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.im]
    simp [dt, h2, h3] at h0
  have hdt : ∀ (s : ℝ) (q : ℂ), dt (z0 + s * ⟨-p.im, p.re⟩) q = dt z0 q + s * cr p q := by
    intro s q
    simp only [dt, cr, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcpp : cr p p = 0 := by simp [cr]; ring
  have hle0 : ∀ q ∈ S, dt z0 q ≤ 1 := by
    intro q hq
    by_cases h : q = p
    · rw [h, h0]
    · exact (h1 q hq h).le
  have hne : (S.filter fun q => 0 < cr p q).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ q ∈ S, cr p q ≤ 0 := by
      intro q hq
      by_contra h
      push Not at h
      have : q ∈ S.filter fun q => 0 < cr p q := by simp [hq, h]
      rw [hemp] at this
      simp at this
    set n := p.re ^ 2 + p.im ^ 2
    set k := -z0.re * p.im + z0.im * p.re with hk
    set s := (|k| + n + 1) / n with hs
    have hs0 : 0 ≤ s := by positivity
    have hsn : s * n = |k| + n + 1 := by rw [hs]; field_simp
    have hK : Kp S (z0 + s * ⟨-p.im, p.re⟩) := by
      intro q hq
      rw [hdt]
      nlinarith [hle0 q hq, hall q hq, mul_nonneg hs0 (neg_nonneg.2 (hall q hq))]
    have h3 := hb _ hK
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at h3
    set a := z0.re + (s * -p.im - 0 * p.re)
    set b := z0.im + (s * p.re + 0 * -p.im)
    have h4 : -a * p.im + b * p.re = k + s * n := by simp only [a, b, k, n]; ring
    have h5 : n + 1 ≤ -a * p.im + b * p.re := by
      rw [h4, hsn]; linarith [neg_abs_le k]
    have h6 : (-a * p.im + b * p.re) ^ 2 ≤ (a ^ 2 + b ^ 2) * n := by
      simp only [n]; nlinarith [sq_nonneg (a * p.re + b * p.im)]
    nlinarith [mul_pos hp2 hp2, mul_lt_mul_of_pos_right h3 hp2]
  obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _ (fun q => (1 - dt z0 q) / cr p q) hne
  rw [Finset.mem_filter] at hq0
  set s := (1 - dt z0 q0) / cr p q0 with hs
  have hq0p : q0 ≠ p := by
    rintro rfl
    have := hq0.2
    rw [hcpp] at this
    exact lt_irrefl _ this
  have hs0 : 0 < s := div_pos (by linarith [h1 q0 hq0.1 hq0p]) hq0.2
  have hK : Kp S (z0 + s * ⟨-p.im, p.re⟩) := by
    intro q hq
    rw [hdt]
    rcases le_or_gt (cr p q) 0 with h | h
    · nlinarith [hle0 q hq, mul_nonneg hs0.le (neg_nonneg.2 h)]
    · have := hmin q (by simp [hq, h])
      have h2 := (le_div_iff₀ h).1 this
      linarith
  have hq0a : dt (z0 + s * ⟨-p.im, p.re⟩) q0 = 1 := by
    rw [hdt, hs]; field_simp [hq0.2.ne']; ring
  have hpa : dt (z0 + s * ⟨-p.im, p.re⟩) p = 1 := by rw [hdt, hcpp, h0]; ring
  obtain ⟨q, hqS, hqa, hqc⟩ := ccwmost S _ q0 hK hq0.1 hq0a
  have hpr : ∀ r ∈ S, dt (z0 + s * ⟨-p.im, p.re⟩) r = 1 → r ≠ p → 0 < cr p r := by
    intro r hr hra hrp
    rw [hdt] at hra
    have := h1 r hr hrp
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hs0.le (neg_nonneg.2 h)]
  have hqp : q ≠ p := by
    rintro rfl
    have h5 := hqc q0 hq0.1 hq0a
    have h6 := hq0.2
    simp only [cr] at h5 h6
    linarith
  refine ⟨q, _, ⟨hpS, hqS.1, hK, hpa, hqa, hpr q hqS.1 hqa hqp, fun r hr hra => ⟨?_, hqc r hr hra⟩⟩, hqS⟩
  by_cases h : r = p
  · rw [h, hcpp]
  · exact (hpr r hr hra h).le

theorem cr_comb (p q r z : ℂ) : cr p q * dt z r = cr r q * dt z p + cr p r * dt z q := by
  simp only [cr, dt]; ring

theorem side_gt (S : Finset ℂ) {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : Sd S r)
    (h1 : 0 < cr p r) (h2 : 0 < cr r q) : cr p q < cr r q + cr p r := by
  obtain ⟨_, z, hz, hz2⟩ := hr
  have hpr : p ≠ r := by rintro rfl; simp only [cr] at h1; linarith
  have hqr : q ≠ r := by rintro rfl; simp only [cr] at h2; linarith
  have := cr_comb p q r z
  rw [hz] at this
  nlinarith [hz2 p hp hpr, hz2 q hq hqr, mul_lt_mul_of_pos_left (hz2 p hp hpr) h2,
    mul_lt_mul_of_pos_left (hz2 q hq hqr) h1]

theorem no_between (S : Finset ℂ) {p q r z : ℂ} (hf : Fl S p q z) (hr : Sd S r)
    (h1 : 0 < cr p r) (h2 : 0 < cr r q) : False := by
  obtain ⟨hp, hq, hK, ha, hb, hc, _⟩ := hf
  have h3 := side_gt S hp hq hr h1 h2
  have h4 := cr_comb p q r z
  rw [ha, hb] at h4
  nlinarith [hK r hr.1, mul_le_mul_of_nonneg_left (hK r hr.1) hc.le]

theorem contig (S : Finset ℂ) {p q r z : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : Sd S r)
    (h0 : 0 < cr p q) (h1 : 0 < cr p r) (h2 : 0 < cr r q) (ha : 1 < dt z p) (hb : 1 < dt z q) :
    1 < dt z r := by
  have h3 := side_gt S hp hq hr h1 h2
  have h4 := cr_comb p q r z
  by_contra h
  push Not at h
  nlinarith [mul_lt_mul_of_pos_left ha h2, mul_lt_mul_of_pos_left hb h1,
    mul_le_mul_of_nonneg_left h h0.le]

theorem gen (S : Finset ℂ) (z : ℂ) (h : ∀ p, Sd S p → dt z p ≤ 1) : Kp S z := by
  classical
  by_contra hn
  unfold Kp at hn
  push Not at hn
  obtain ⟨q0, hq0, h0⟩ := hn
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image S (fun r => dt z r) ⟨q0, hq0⟩
  set M := dt z q with hM
  have hM1 : 1 < M := lt_of_lt_of_le h0 (hmax q0 hq0)
  have hdt : ∀ r, dt (((M⁻¹ : ℝ) : ℂ) * z) r = M⁻¹ * dt z r := by
    intro r
    simp only [dt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hMi : 0 < M⁻¹ := by positivity
  have hMM : M⁻¹ * M = 1 := inv_mul_cancel₀ (by positivity)
  have hK : Kp S (((M⁻¹ : ℝ) : ℂ) * z) := by
    intro r hr
    rw [hdt]
    have := mul_le_mul_of_nonneg_left (hmax r hr) hMi.le
    linarith
  obtain ⟨p, hpS, hpa, _⟩ := ccwmost S _ q hK hq (by rw [hdt, ← hM, hMM])
  rw [hdt] at hpa
  have h3 := h p hpS
  have h4 : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
  nlinarith [mul_le_mul_of_nonneg_left h3 hMi.le]

theorem cr_sin (p q : ℂ) : cr p q = ‖p‖ * ‖q‖ * Real.sin (q.arg - p.arg) := by
  have h1 := Complex.norm_mul_cos_arg p
  have h2 := Complex.norm_mul_sin_arg p
  have h3 := Complex.norm_mul_cos_arg q
  have h4 := Complex.norm_mul_sin_arg q
  rw [Real.sin_sub]
  simp only [cr]
  rw [← h1, ← h2, ← h3, ← h4]
  ring

theorem cr_pos1 {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (0 < q.arg - p.arg ∧ q.arg - p.arg < Real.pi) ∨ q.arg - p.arg < -Real.pi) : 0 < cr p q := by
  rw [cr_sin]
  have h1 : 0 < ‖p‖ * ‖q‖ := by positivity
  apply mul_pos h1
  rcases h with ⟨h2, h3⟩ | h2
  · exact Real.sin_pos_of_pos_of_lt_pi h2 h3
  · rw [← Real.sin_add_two_pi]
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [Complex.neg_pi_lt_arg q, Complex.arg_le_pi p]
    · linarith

theorem cr_pos2 {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (h : 0 < cr p q) :
    (0 < q.arg - p.arg ∧ q.arg - p.arg < Real.pi) ∨ q.arg - p.arg < -Real.pi := by
  rw [cr_sin] at h
  have h1 : 0 < ‖p‖ * ‖q‖ := by positivity
  have h2 : 0 < Real.sin (q.arg - p.arg) := (mul_pos_iff_of_pos_left h1).1 h
  by_contra hc
  push Not at hc
  obtain ⟨h3, h4⟩ := hc
  rcases le_or_gt (q.arg - p.arg) 0 with h5 | h5
  · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h5 h4]
  · have h6 := h3 h5
    have : 0 ≤ Real.sin (q.arg - p.arg - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Complex.arg_le_pi q, Complex.neg_pi_lt_arg p])
    rw [Real.sin_sub_pi] at this
    linarith

theorem polygon (S : Finset ℂ) (hb : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 < 1)
    (hneg : ∀ p ∈ S, -p ∈ S) :
    ∃ (E : ℕ) (hE : 1 ≤ E) (P : Fin (2 * E) → ℂ), Function.Injective P ∧
      (∀ k, Sd S (P k)) ∧ (∀ p, Sd S p → ∃ k, P k = p) ∧
      (∀ k : Fin (2 * E), P ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩ = - P k) ∧
      (∀ k : Fin (2 * E), ∃ z, Fl S (P k) (P ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩) z) ∧
      (∀ z k l, k < l → 1 < dt z (P k) → 1 < dt z (P l) →
        (∀ i, k ≤ i → i ≤ l → 1 < dt z (P i)) ∨ (∀ i, i ≤ k ∨ l ≤ i → 1 < dt z (P i))) ∧
      (∀ z, (∀ k, dt z (P k) ≤ 1) → Kp S z) := by
  classical
  set T := S.filter (Sd S) with hT
  have memT : ∀ p, p ∈ T ↔ Sd S p := fun p => by
    rw [hT, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hnegT : ∀ p, Sd S p → Sd S (-p) := by
    rintro p ⟨hp, z, h1, h2⟩
    refine ⟨hneg p hp, -z, by simpa [dt] using h1, fun q hq hqp => ?_⟩
    have := h2 (-q) (hneg q hq) (fun h => hqp (by rw [← h, neg_neg]))
    simpa [dt] using this
  have hne0 : ∀ p, Sd S p → p ≠ 0 := by
    rintro p ⟨_, z, h1, _⟩ rfl
    simp [dt] at h1
  have hinj : ∀ p q, Sd S p → Sd S q → p.arg = q.arg → p = q := by
    intro p q hp hq h
    by_contra hpq
    obtain ⟨c, hc, hcq⟩ : ∃ c : ℝ, 0 < c ∧ p = c * q := by
      refine ⟨‖p‖ / ‖q‖, div_pos (norm_pos_iff.2 (hne0 p hp)) (norm_pos_iff.2 (hne0 q hq)), ?_⟩
      have := (Complex.arg_eq_arg_iff (hne0 p hp) (hne0 q hq)).1 h
      have hq' : ((‖p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne0 p hp)).ne'
      have hq'' : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne0 q hq)).ne'
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hq'] at this
      rw [div_mul_eq_mul_div, eq_div_iff hq'']
      linear_combination this
    have hd : ∀ z, dt z p = c * dt z q := by
      intro z; rw [hcq]
      simp only [dt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    obtain ⟨hpS, z, h1, h2⟩ := hp
    obtain ⟨hqS, w, h3, h4⟩ := hq
    have h5 := h2 q hqS (Ne.symm hpq)
    have h6 := h4 p hpS hpq
    rw [hd] at h1 h6
    rw [h3] at h6
    nlinarith
  set Tm := T.filter (fun p => p.arg ≤ 0) with hTm
  set Θ := Tm.image Complex.arg with hΘ
  set E := Θ.card with hEdef
  have hTne : ∃ p, Sd S p := by
    by_contra h
    push Not at h
    have := hb 2 (gen S 2 fun p hp => absurd hp (h p))
    norm_num at this
  have hargneg : ∀ p : ℂ, p ≠ 0 → p.arg ≤ 0 → (-p).arg = p.arg + Real.pi := by
    intro p hp h
    rw [Complex.arg_neg_eq_arg_add_pi_iff]
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Complex.arg_neg_iff.1 h)
    · rw [Complex.arg_eq_zero_iff] at h
      refine Or.inr ⟨h.2, lt_of_le_of_ne h.1 fun h1 => hp (Complex.ext h1.symm h.2)⟩
  have hargneg2 : ∀ p : ℂ, p ≠ 0 → 0 < p.arg → (-p).arg = p.arg - Real.pi := by
    intro p hp h
    rw [Complex.arg_neg_eq_arg_sub_pi_iff]
    by_cases h1 : 0 < p.im
    · exact Or.inl h1
    · right
      have h2 : p.im = 0 := le_antisymm (not_lt.1 h1) (Complex.arg_nonneg_iff.1 h.le)
      refine ⟨h2, ?_⟩
      by_contra h3
      push Not at h3
      exact h.ne' (Complex.arg_eq_zero_iff.2 ⟨h3, h2⟩)
  have hE : 1 ≤ E := by
    obtain ⟨p, hp⟩ := hTne
    apply Finset.card_pos.2
    rcases le_or_gt p.arg 0 with h | h
    · exact ⟨p.arg, Finset.mem_image_of_mem _ (by simp [hTm, memT, hp, h])⟩
    · refine ⟨(-p).arg, Finset.mem_image_of_mem _ ?_⟩
      rw [hTm, Finset.mem_filter, memT, hargneg2 p (hne0 p hp) h]
      exact ⟨hnegT p hp, by linarith [Complex.arg_le_pi p]⟩
  let e := Θ.orderEmbOfFin rfl
  have he : ∀ i, e i ∈ Θ := fun i => Finset.orderEmbOfFin_mem Θ rfl i
  have he2 : ∀ i, ∃ p, Sd S p ∧ p.arg = e i ∧ e i ≤ 0 := by
    intro i
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 (he i)
    rw [hTm, Finset.mem_filter, memT] at hp
    exact ⟨p, hp.1, hpe, hpe ▸ hp.2⟩
  choose f hf1 hf2 hf3 using he2
  let P : Fin (2 * E) → ℂ := fun k =>
    if h : k.1 < E then f ⟨k.1, h⟩ else - f ⟨k.1 - E, by have := k.2; omega⟩
  have hP1 : ∀ (k : Fin (2 * E)) (h : k.1 < E), P k = f ⟨k.1, h⟩ := fun k h => by simp [P, h]
  have hP2 : ∀ (k : Fin (2 * E)) (h : ¬ k.1 < E),
      P k = - f ⟨k.1 - E, by have := k.2; omega⟩ := fun k h => by simp [P, h]
  have hPS : ∀ k, Sd S (P k) := by
    intro k
    by_cases h : k.1 < E
    · rw [hP1 k h]; exact hf1 _
    · rw [hP2 k h]; exact hnegT _ (hf1 _)
  have hfneg : ∀ i, (-(f i)).arg = e i + Real.pi := by
    intro i
    rw [hargneg _ (hne0 _ (hf1 i)) (by rw [hf2]; exact hf3 i), hf2]
  have hmono : ∀ k l : Fin (2 * E), k < l → (P k).arg < (P l).arg := by
    intro k l hkl
    have hkl' : k.1 < l.1 := hkl
    by_cases h1 : k.1 < E
    · by_cases h2 : l.1 < E
      · rw [hP1 k h1, hP1 l h2, hf2, hf2]
        exact e.strictMono (by exact hkl')
      · rw [hP1 k h1, hP2 l h2, hf2, hfneg]
        have h3 := hf3 ⟨k.1, h1⟩
        have h4 := Complex.neg_pi_lt_arg (f ⟨l.1 - E, by have := l.2; omega⟩)
        rw [hf2] at h4
        linarith
    · have h2 : ¬ l.1 < E := by omega
      rw [hP2 k h1, hP2 l h2, hfneg, hfneg]
      have : e ⟨k.1 - E, by have := k.2; omega⟩ < e ⟨l.1 - E, by have := l.2; omega⟩ :=
        e.strictMono (by change k.1 - E < l.1 - E; omega)
      linarith
  have hsurj : ∀ p, Sd S p → ∃ k, P k = p := by
    intro p hp
    have key : ∀ q, Sd S q → q.arg ≤ 0 → ∃ i, f i = q := by
      intro q hq h
      have : q.arg ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simp [hTm, memT, hq, h]))
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hinj _ _ (hf1 i) hq (by rw [hf2, hi])⟩
    rcases le_or_gt p.arg 0 with h | h
    · obtain ⟨i, hi⟩ := key p hp h
      exact ⟨⟨i.1, by have := i.2; omega⟩, by rw [hP1 _ i.2]; exact hi⟩
    · obtain ⟨i, hi⟩ := key (-p) (hnegT p hp) (by
        rw [hargneg2 p (hne0 p hp) h]; linarith [Complex.arg_le_pi p])
      refine ⟨⟨i.1 + E, by have := i.2; omega⟩, ?_⟩
      rw [hP2 _ (by simp)]
      have : (⟨i.1 + E - E, by have := i.2; omega⟩ : Fin E) = i := Fin.ext (by simp)
      simp only [this, hi, neg_neg]
  have hPinj : Function.Injective P := by
    intro k l h
    rcases lt_trichotomy k l with h1 | h1 | h1
    · exact absurd (hmono k l h1) (by rw [h]; exact lt_irrefl _)
    · exact h1
    · exact absurd (hmono l k h1) (by rw [h]; exact lt_irrefl _)
  have hP0 : ∀ k, P k ≠ 0 := fun k => hne0 _ (hPS k)
  have hrange : ∀ k l, (P l).arg - (P k).arg < 2 * Real.pi := fun k l => by
    linarith [Complex.neg_pi_lt_arg (P k), Complex.arg_le_pi (P l)]
  refine ⟨E, hE, P, hPinj, hPS, hsurj, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h : k.1 < E
    · have h1 : (k.1 + E) % (2 * E) = k.1 + E := Nat.mod_eq_of_lt (by omega)
      rw [hP2 _ (by simp [h1]), hP1 k h]
      congr 2
      exact Fin.ext (by simp [h1])
    · have h1 : (k.1 + E) % (2 * E) = k.1 - E := by
        have := k.2
        rw [show k.1 + E = (k.1 - E) + 2 * E by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hP1 _ (by have := k.2; simp only [h1]; omega), hP2 k h, neg_neg]
      congr 1
      exact Fin.ext h1
  · intro k
    obtain ⟨q, z, hfl, hq⟩ := next_ex S hb (P k) (hPS k)
    obtain ⟨j, rfl⟩ := hsurj q hq
    refine ⟨z, ?_⟩
    have hc := cr_pos2 (hP0 k) (hP0 j) hfl.2.2.2.2.2.1
    have hj : (⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩ : Fin (2 * E)) = j := by
      by_contra hne
      set n : Fin (2 * E) := ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩ with hn
      apply no_between S hfl (hPS n)
      · -- cr (P k) (P n)
        apply cr_pos1 (hP0 _) (hP0 _)
        by_cases hlast : k.1 + 1 < 2 * E
        · have hn1 : n.1 = k.1 + 1 := by simp [hn, Nat.mod_eq_of_lt hlast]
          have hkn : k < n := by change k.1 < n.1; omega
          have h1 := hmono k n hkn
          left
          refine ⟨by linarith, ?_⟩
          rcases hc with ⟨h2, h3⟩ | h2
          · have hkj : k < j := by
              by_contra h
              rcases (not_lt.1 h).lt_or_eq with h | h
              · linarith [hmono j k h]
              · rw [h] at h2; linarith
            have hnj : n < j := by
              have h5 : k.1 < j.1 := hkj
              have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
              change n.1 < j.1; omega
            linarith [hmono n j hnj]
          · linarith [hrange j n]
        · have hk1 : k.1 + 1 = 2 * E := by have := k.2; omega
          have hn1 : n.1 = 0 := by simp [hn, hk1]
          right
          have hnj : n < j := by
            have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
            change n.1 < j.1; omega
          have h1 := hmono n j hnj
          rcases hc with ⟨h2, h3⟩ | h2
          · exfalso
            have : j ≤ k := by change j.1 ≤ k.1; have := j.2; omega
            rcases this.lt_or_eq with h | h
            · linarith [hmono j k h]
            · rw [h] at h2; linarith
          · linarith
      · apply cr_pos1 (hP0 _) (hP0 _)
        by_cases hlast : k.1 + 1 < 2 * E
        · have hn1 : n.1 = k.1 + 1 := by simp [hn, Nat.mod_eq_of_lt hlast]
          have hkn : k < n := by change k.1 < n.1; omega
          have h1 := hmono k n hkn
          rcases hc with ⟨h2, h3⟩ | h2
          · have hkj : k < j := by
              by_contra h
              rcases (not_lt.1 h).lt_or_eq with h | h
              · linarith [hmono j k h]
              · rw [h] at h2; linarith
            have hnj : n < j := by
              have h5 : k.1 < j.1 := hkj
              have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
              change n.1 < j.1; omega
            left
            exact ⟨by linarith [hmono n j hnj], by linarith⟩
          · right; linarith
        · have hk1 : k.1 + 1 = 2 * E := by have := k.2; omega
          have hn1 : n.1 = 0 := by simp [hn, hk1]
          have hnj : n < j := by
            have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
            change n.1 < j.1; omega
          have h1 := hmono n j hnj
          left
          rcases hc with ⟨h2, h3⟩ | h2
          · exfalso
            have : j ≤ k := by change j.1 ≤ k.1; have := j.2; omega
            rcases this.lt_or_eq with h | h
            · linarith [hmono j k h]
            · rw [h] at h2; linarith
          · exact ⟨by linarith, by linarith [hrange n k]⟩
    rw [hj]; exact hfl
  · intro z k l hkl hk hl
    have h1 := hmono k l hkl
    rcases lt_trichotomy ((P l).arg - (P k).arg) Real.pi with h2 | h2 | h2
    · left
      intro i hki hil
      rcases hki.lt_or_eq with hki | rfl
      swap; · exact hk
      rcases hil.lt_or_eq with hil | rfl
      swap; · exact hl
      have h3 := hmono _ _ hki
      have h4 := hmono _ _ hil
      exact contig S (hPS k).1 (hPS l).1 (hPS i)
        (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith⟩))
        (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith⟩))
        (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith⟩)) hk hl
    · exfalso
      have h3 : cr (P k) (P l) = 0 := by rw [cr_sin, h2, Real.sin_pi, mul_zero]
      have h4 : (P l) = -(P k) ∨ True := Or.inr trivial
      have e1 := Complex.norm_mul_cos_arg (P k)
      have e2 := Complex.norm_mul_sin_arg (P k)
      have e3 := Complex.norm_mul_cos_arg (P l)
      have e4 := Complex.norm_mul_sin_arg (P l)
      rw [show (P l).arg = (P k).arg + Real.pi by linarith, Real.cos_add_pi] at e3
      rw [show (P l).arg = (P k).arg + Real.pi by linarith, Real.sin_add_pi] at e4
      have a1 : 0 < ‖P k‖ := norm_pos_iff.2 (hP0 k)
      have a2 : 0 < ‖P l‖ := norm_pos_iff.2 (hP0 l)
      simp only [dt] at hk hl
      rw [← e1, ← e2] at hk
      rw [← e3, ← e4] at hl
      set c := z.re * Real.cos (P k).arg + z.im * Real.sin (P k).arg with hcdef
      have b1 : 1 < ‖P k‖ * c := by rw [hcdef]; linarith
      have b2 : 1 < ‖P l‖ * (-c) := by rw [hcdef]; linarith
      have b3 : 0 < c := by
        by_contra h; push Not at h; nlinarith [mul_nonneg a1.le (neg_nonneg.2 h)]
      nlinarith [mul_pos a2 b3]
    · right
      intro i hi
      have hlk : 0 < cr (P l) (P k) := cr_pos1 (hP0 _) (hP0 _) (Or.inr (by linarith))
      rcases hi with hi | hi
      · rcases hi.lt_or_eq with hi | rfl
        swap; · exact hk
        have h3 := hmono _ _ hi
        exact contig S (hPS l).1 (hPS k).1 (hPS i) hlk
          (cr_pos1 (hP0 _) (hP0 _) (Or.inr (by linarith)))
          (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith [hrange i l]⟩)) hl hk
      · rcases hi.lt_or_eq with hi | rfl
        swap; · exact hl
        have h3 := hmono _ _ hi
        exact contig S (hPS l).1 (hPS k).1 (hPS i) hlk
          (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith [hrange k i]⟩))
          (cr_pos1 (hP0 _) (hP0 _) (Or.inr (by linarith))) hl hk
  · intro z h
    apply gen
    intro p hp
    obtain ⟨k, rfl⟩ := hsurj p hp
    exact h k
/-- products along an orbit -/
def cyc {M ι : Type*} [Monoid M] (f : ι → M) (σ : ι → ι) (k : ι) : ℕ → M
  | 0 => 1
  | j + 1 => cyc f σ k j * f (σ^[j] k)

theorem cyc_ofFn {M ι : Type*} [Monoid M] (f : ι → M) (σ : ι → ι) (k : ι) (n : ℕ) :
    (List.ofFn fun i : Fin n => f (σ^[i.1] k)).prod = cyc f σ k n := by
  induction n with
  | zero => simp [cyc]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.prod_cons, List.prod_nil, mul_one]
    rw [ih, cyc]

theorem cyc_map {M N ι : Type*} [Monoid M] [Monoid N] (F : M →* N) (f : ι → M) (σ : ι → ι) (k : ι)
    (n : ℕ) : F (cyc f σ k n) = cyc (fun i => F (f i)) σ k n := by
  induction n with
  | zero => simp [cyc]
  | succ n ih => rw [cyc, cyc, map_mul, ih]

inductive Rch {G R ι : Type*} [Group G] [Group R] (h : G → ℝ) (γ : ι → G) (X : ι → R) (g0 : G) :
    G → R → Prop
  | base : Rch h γ X g0 g0 1
  | step (g : G) (k : ι) (x : R) : h (g * γ k) < h g → Rch h γ X g0 (g * γ k) x →
      Rch h γ X g0 g (x * (X k)⁻¹)

theorem pres {G : Type*} [Group G] {E : ℕ} (hE : 1 ≤ E) (sp : Fin (2 * E) → Fin (2 * E))
    (γ : Fin (2 * E) → G)
    (nxt σ : Fin (2 * E) → Fin (2 * E))
    (hnxt : nxt = fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩)
    (hσ : σ = fun k => nxt (sp k))
    (rels : Set (FreeGroup (Fin (2 * E))))
    (hrels : rels = { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
          (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
            FreeGroup.of (σ^[i.1] k)).prod) })
    (hsp : ∀ k, sp (sp k) = k) (hγ1 : ∀ k, γ k ≠ 1) (hinv : ∀ k, γ k * γ (sp k) = 1)
    (hcyc : ∀ k, cyc γ σ k (Function.minimalPeriod σ k) = 1)
    (h : G → ℝ) (hfin : ∀ M, {g | h g ≤ M}.Finite) (hinj : Function.Injective h)
    (hdesc : ∀ g g', h g' < h g → ∃ k, h (g * γ k) < h g)
    (hvert : ∀ g k, h (g * γ k) < h g → h (g * γ (nxt k)) < h g → ∀ j, 0 < j →
      j < Function.minimalPeriod σ (nxt k) → h (g * cyc γ σ (nxt k) j) < h g)
    (hcont : ∀ g k l, k < l → h (g * γ k) < h g → h (g * γ l) < h g →
      (∀ i, k ≤ i → i ≤ l → h (g * γ i) < h g) ∨ (∀ i, i ≤ k ∨ l ≤ i → h (g * γ i) < h g)) :
    Nonempty (G ≃* PresentedGroup rels) := by
  classical
  let X : Fin (2 * E) → PresentedGroup rels := fun k => PresentedGroup.of k
  have hXinv : ∀ k, X k * X (sp k) = 1 := by
    intro k
    have h1 : PresentedGroup.mk rels (FreeGroup.of k * FreeGroup.of (sp k)) = 1 :=
      PresentedGroup.one_of_mem (by rw [hrels]; exact Or.inl ⟨k, rfl⟩)
    rw [map_mul] at h1
    exact h1
  have hXcyc : ∀ k, cyc X σ k (Function.minimalPeriod σ k) = 1 := by
    intro k
    have h1 : PresentedGroup.mk rels ((List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
            FreeGroup.of (σ^[i.1] k)).prod) = 1 :=
      PresentedGroup.one_of_mem (by rw [hrels]; exact Or.inr ⟨k, rfl⟩)
    rw [cyc_ofFn (fun k => FreeGroup.of k) σ k, cyc_map] at h1
    exact h1
  have hnxtinj : Function.Injective nxt := by
    apply Finite.injective_iff_surjective.2
    intro j
    by_cases hj : j.1 = 0
    · refine ⟨⟨2 * E - 1, by omega⟩, ?_⟩
      rw [hnxt]; apply Fin.ext
      simp only [hj]
      rw [show 2 * E - 1 + 1 = 2 * E by omega, Nat.mod_self]
    · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
      rw [hnxt]; apply Fin.ext
      simp only
      rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hspinj : Function.Injective sp := fun a b hab => by rw [← hsp a, hab, hsp]
  have hσinj : Function.Injective σ := by
    rw [hσ]; exact hnxtinj.comp hspinj
  have hper : ∀ k, 0 < Function.minimalPeriod σ k := fun k =>
    Function.minimalPeriod_pos_of_mem_periodicPts (hσinj.mem_periodicPts k)
  -- strong induction on h
  have wf : ∀ (Q : G → Prop), (∀ g, (∀ g', h g' < h g → Q g') → Q g) → ∀ g, Q g := by
    intro Q hQ
    have : ∀ n : ℕ, ∀ g, (hfin (h g)).toFinset.card ≤ n → Q g := by
      intro n
      induction n with
      | zero =>
        intro g hg
        have : g ∈ (hfin (h g)).toFinset := by simp
        have := Finset.card_pos.2 ⟨g, this⟩
        omega
      | succ n ih =>
        intro g hg
        apply hQ
        intro g' hg'
        apply ih
        have : (hfin (h g')).toFinset ⊂ (hfin (h g)).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨g, by simp, by simpa using hg'⟩
          · intro a ha
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
            linarith
        have := Finset.card_lt_card this
        omega
    exact fun g => this _ g le_rfl
  obtain ⟨g0, hg0⟩ : ∃ g0, ∀ g, h g0 ≤ h g := by
    by_contra hc
    push Not at hc
    exact wf (fun _ => False) (fun g hg => by obtain ⟨g', hg'⟩ := hc g; exact hg g' hg') 1
  let R := Rch h γ X g0
  have hγsp : ∀ k, γ (sp k) = (γ k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (hinv k)
  have hXsp : ∀ k, X (sp k) = (X k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (hXinv k)
  -- one-step transport
  have K : ∀ g k x, (∃! y, R (g * γ k) y) → (∃! y, R g y) → R g x → R (g * γ k) (x * X k) := by
    intro g k x h1 h2 hx
    have hne : h (g * γ k) ≠ h g := fun he => hγ1 k (by simpa using hinj he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨y, hy, _⟩ := h1
      have h3 : R g (y * (X k)⁻¹) := Rch.step g k y hlt hy
      have := h2.unique hx h3
      rw [this, inv_mul_cancel_right]; exact hy
    · have h3 : g * γ k * γ (sp k) = g := by rw [mul_assoc, hinv, mul_one]
      have h4 : R (g * γ k) (x * (X (sp k))⁻¹) :=
        Rch.step (g * γ k) (sp k) x (by rw [h3]; exact hgt) (by rw [h3]; exact hx)
      rw [hXsp, inv_inv] at h4; exact h4
  have main : ∀ g, ∃! x, R g x := by
    apply wf
    intro g ih
    by_cases hmin : g = g0
    · subst hmin
      refine ⟨1, Rch.base, ?_⟩
      intro y hy
      cases hy with
      | base => rfl
      | step _ k x h1 h2 => exact absurd h1 (not_lt.2 (hg0 _))
    -- relation between descents
    have adj : ∀ k, h (g * γ k) < h g → h (g * γ (nxt k)) < h g → ∀ x y, R (g * γ k) x →
        R (g * γ (nxt k)) y → x * (X k)⁻¹ = y * (X (nxt k))⁻¹ := by
      intro k h1 h2 x y hx hy
      set k' := nxt k with hk'
      set m := Function.minimalPeriod σ k' with hm
      have hv : ∀ j, 0 < j → j < m → h (g * cyc γ σ k' j) < h g := hvert g k h1 h2
      have hm0 := hper k'
      have hstep : ∀ j, j + 1 < m → R (g * cyc γ σ k' (j + 1)) (y * (X k')⁻¹ * cyc X σ k' (j + 1)) := by
        intro j
        induction j with
        | zero =>
          intro _
          simp only [cyc, one_mul, Function.iterate_zero, id, zero_add, inv_mul_cancel_right]
          exact hy
        | succ j ihj =>
          intro hj
          have h3 := ihj (by omega)
          have e1 : g * cyc γ σ k' (j + 1 + 1) = g * cyc γ σ k' (j + 1) * γ (σ^[j + 1] k') := by
            rw [mul_assoc]; rfl
          have e2 : y * (X k')⁻¹ * cyc X σ k' (j + 1 + 1) =
              y * (X k')⁻¹ * cyc X σ k' (j + 1) * X (σ^[j + 1] k') := by
            rw [mul_assoc _ _ (X (σ^[j + 1] k'))]; rfl
          rw [e1, e2]
          apply K _ _ _ _ _ h3
          · rw [← e1]
            exact ih _ (hv (j + 1 + 1) (by omega) hj)
          · exact ih _ (hv (j + 1) (by omega) (by omega))
      have hlast : sp (σ^[m - 1] k') = k := by
        apply hnxtinj
        have : σ (σ^[m - 1] k') = k' := by
          rw [← Function.iterate_succ_apply' σ (m - 1) k', show (m - 1).succ = m by omega]
          exact Function.iterate_minimalPeriod
        rw [hσ] at this
        rw [hσ]
        exact this
      have hl2 : σ^[m - 1] k' = sp k := by rw [← hlast, hsp]
      have c1 : cyc γ σ k' (m - 1) = γ k := by
        have := hcyc k'
        rw [← hm, show m = m - 1 + 1 by omega, cyc, hl2, hγsp] at this
        exact mul_inv_eq_one.1 this
      have c2 : cyc X σ k' (m - 1) = X k := by
        have := hXcyc k'
        rw [← hm, show m = m - 1 + 1 by omega, cyc, hl2, hXsp] at this
        exact mul_inv_eq_one.1 this
      have hm1 : m - 1 ≠ 0 := by
        intro h0
        rw [h0] at c1
        exact hγ1 k c1.symm
      have h5 := hstep (m - 1 - 1) (by omega)
      rw [show m - 1 - 1 + 1 = m - 1 by omega, c1, c2] at h5
      have := (ih _ h1).unique hx h5
      rw [this, mul_inv_cancel_right]
    let rel : Fin (2 * E) → Fin (2 * E) → Prop := fun k l => ∀ x y, R (g * γ k) x →
      R (g * γ l) y → x * (X k)⁻¹ = y * (X l)⁻¹
    have rrefl : ∀ k, h (g * γ k) < h g → rel k k := by
      intro k hk x y hx hy
      rw [(ih _ hk).unique hx hy]
    have rtrans : ∀ k l m, h (g * γ l) < h g → rel k l → rel l m → rel k m := by
      intro k l m hl h1 h2 x z hx hz
      obtain ⟨y, hy, _⟩ := ih _ hl
      rw [h1 x y hx hy, h2 y z hy hz]
    have rsymm : ∀ k l, rel k l → rel l k := fun k l h1 x y hx hy => (h1 y x hy hx).symm
    have arc : ∀ (k : Fin (2 * E)) (n : ℕ) (hn : k.1 + n < 2 * E),
        (∀ i : Fin (2 * E), k.1 ≤ i.1 → i.1 ≤ k.1 + n → h (g * γ i) < h g) →
        rel k ⟨k.1 + n, hn⟩ := by
      intro k n
      induction n with
      | zero => intro hn hD; exact rrefl k (hD k le_rfl (by omega))
      | succ n ihn =>
        intro hn hD
        have h1 := ihn (by omega) (fun i h1 h2 => hD i h1 (by omega))
        have h2 : nxt ⟨k.1 + n, by omega⟩ = ⟨k.1 + (n + 1), hn⟩ := by
          rw [hnxt]; apply Fin.ext
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine rtrans _ _ _ (hD ⟨k.1 + n, by omega⟩ (by simp) (by simp)) h1 ?_
        have h3 := adj ⟨k.1 + n, by omega⟩ (hD _ (by simp) (by simp))
          (by rw [h2]; exact hD _ (by simp) (by simp))
        rw [h2] at h3
        exact h3
    have rlt : ∀ k l, k < l → h (g * γ k) < h g → h (g * γ l) < h g → rel k l := by
      intro k l hkl hk hl
      have hkl' : k.1 < l.1 := hkl
      rcases hcont g k l hkl hk hl with hD | hD
      · have := arc k (l.1 - k.1) (by have := l.2; omega) (fun i h1 h2 => hD i h1 (by
          change i.1 ≤ l.1; omega))
        have h2 : (⟨k.1 + (l.1 - k.1), by have := l.2; omega⟩ : Fin (2 * E)) = l :=
          Fin.ext (by simp only; omega)
        rwa [h2] at this
      · apply rsymm
        have hl2 := l.2
        have a1 := arc l (2 * E - 1 - l.1) (by omega) (fun i h1 h2 => hD i (Or.inr h1))
        have a2 := arc ⟨0, by omega⟩ k.1 (by simp) (fun i h1 h2 => hD i (Or.inl (by
          change i.1 ≤ k.1; simpa using h2)))
        have e1 : (⟨l.1 + (2 * E - 1 - l.1), by omega⟩ : Fin (2 * E)) = ⟨2 * E - 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        have e2 : (⟨0 + k.1, by simp⟩ : Fin (2 * E)) = k := Fin.ext (by simp)
        have e3 : nxt ⟨2 * E - 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [hnxt]; apply Fin.ext
          simp only
          rw [show 2 * E - 1 + 1 = 2 * E by omega, Nat.mod_self]
        have d1 : h (g * γ ⟨2 * E - 1, by omega⟩) < h g :=
          hD _ (Or.inr (by change l.1 ≤ 2 * E - 1; omega))
        have d2 : h (g * γ ⟨0, by omega⟩) < h g := hD _ (Or.inl (by change 0 ≤ k.1; omega))
        have a3 := adj ⟨2 * E - 1, by omega⟩ d1 (by rw [e3]; exact d2)
        rw [e3] at a3
        rw [e1] at a1
        simp only [e2] at a2
        exact rtrans _ _ _ d2 (rtrans _ _ _ d1 a1 a3) a2
    have rall : ∀ k l, h (g * γ k) < h g → h (g * γ l) < h g → rel k l := by
      intro k l hk hl
      rcases lt_trichotomy k l with h1 | h1 | h1
      · exact rlt k l h1 hk hl
      · subst h1; exact rrefl k hk
      · exact rsymm _ _ (rlt l k h1 hl hk)
    have hlt : h g0 < h g := lt_of_le_of_ne (hg0 g) fun he => hmin (hinj he).symm
    obtain ⟨k, hk⟩ := hdesc g g0 hlt
    obtain ⟨x, hx, _⟩ := ih _ hk
    refine ⟨x * (X k)⁻¹, Rch.step g k x hk hx, ?_⟩
    intro y hy
    cases hy with
    | base => exact absurd rfl hmin
    | step _ l x' h1 h2 => exact rall l k h1 hk x' x h2 hx
  choose ψ hψ hψu using main
  have hψγ : ∀ g k, ψ (g * γ k) = ψ g * X k := fun g k =>
    (hψu _ _ (K g k _ ⟨_, hψ _, hψu _⟩ ⟨_, hψ _, hψu _⟩ (hψ g))).symm
  let φ : PresentedGroup rels →* G := PresentedGroup.toGroup (f := γ) (by
    intro r hr
    rw [hrels] at hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [hinv]
    · rw [cyc_ofFn (fun k => FreeGroup.of k) σ k, cyc_map]
      simpa using hcyc k)
  have hφ : ∀ k, φ (X k) = γ k := fun k => PresentedGroup.toGroup.of _
  have hψφ0 : ∀ x : FreeGroup (Fin (2 * E)), ∀ g, ψ (g * φ (PresentedGroup.mk rels x)) =
      ψ g * PresentedGroup.mk rels x := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => intro g; simp
    | of k => intro g; have := hψγ g k; rw [← hφ] at this; exact this
    | inv_of k _ =>
      intro g
      have h1 := hψγ (g * (γ k)⁻¹) k
      rw [inv_mul_cancel_right, ← hφ] at h1
      rw [map_inv, map_inv]
      change ψ (g * (φ (X k))⁻¹) = ψ g * (X k)⁻¹
      rw [h1, mul_inv_cancel_right]
    | mul a b ha hb =>
      intro g
      rw [map_mul, map_mul, ← mul_assoc, hb, ha, mul_assoc]
  have hψφ : ∀ x : PresentedGroup rels, ∀ g, ψ (g * φ x) = ψ g * x := by
    intro x
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective rels x
    exact hψφ0 x
  have hinjφ : Function.Injective φ := by
    intro x y hxy
    have h1 := hψφ x 1
    have h2 := hψφ y 1
    rw [hxy, h2] at h1
    exact (mul_left_cancel h1).symm
  have hreach : ∀ g, ∃ x, g = g0 * φ x := by
    apply wf
    intro g ih
    by_cases hmin : g = g0
    · exact ⟨1, by rw [map_one, mul_one, hmin]⟩
    · obtain ⟨k, hk⟩ := hdesc g g0 (lt_of_le_of_ne (hg0 g) fun he => hmin (hinj he).symm)
      obtain ⟨x, hx⟩ := ih _ hk
      refine ⟨x * (X k)⁻¹, ?_⟩
      rw [map_mul, map_inv, hφ, ← mul_assoc, ← hx, mul_inv_cancel_right]
  have hsurjφ : Function.Surjective φ := by
    intro g
    obtain ⟨x0, h0⟩ := hreach 1
    obtain ⟨x, hx⟩ := hreach g
    refine ⟨x0⁻¹ * x, ?_⟩
    rw [map_mul, map_inv, hx, ← eq_inv_of_mul_eq_one_left h0.symm]
  exact ⟨(MulEquiv.ofBijective φ ⟨hinjφ, hsurjφ⟩).symm⟩
abbrev V := ℝ × ℝ × ℝ
def fm (v w : V) : ℝ := v.1 * w.1 - v.2.1 * w.2.1 - v.2.2 * w.2.2
def Jj (v : V) : V := (v.1, -v.2.1, -v.2.2)
def e0 : V := (1, 0, 0)
def dd (v x y : V) : ℝ := v.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) - v.2.1 * (x.1 * y.2.2 - x.2.2 * y.1)
  + v.2.2 * (x.1 * y.2.1 - x.2.1 * y.1)
def HH (v : V) : Prop := 0 < v.1 ∧ fm v v = 1

structure Act (G : Type*) [Group G] where
  ρ : G → V →ₗ[ℝ] V
  mul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v)
  one : ∀ v, ρ 1 v = v
  form : ∀ g v x, fm (ρ g v) (ρ g x) = fm v x
  det : ∀ g v x y, dd (ρ g v) (ρ g x) (ρ g y) = dd v x y
  pos : ∀ g v, 0 < v.1 → 0 ≤ fm v v → 0 < (ρ g v).1
  fin : ∀ M : ℝ, {g | (ρ g e0).1 ≤ M}.Finite
  tf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g
  w : G → G
  hw : ∀ g v, ρ (w g) v = Jj (ρ g (Jj v))
  bdd : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ y : V, y.1 = 1 → y.2.1 ^ 2 + y.2.2 ^ 2 < 1 →
    (∀ g, y.1 ≤ fm y (ρ g e0)) → y.2.1 ^ 2 + y.2.2 ^ 2 ≤ R
  fix : ∃ y1, HH y1 ∧ (∃ h, ρ h y1 = Jj y1) ∧ (∀ g, ρ g y1 ≠ e0) ∧
    ∀ y, HH y → (∃ h, ρ h y = Jj y) → (∃ g, ρ g y = e0) ∨ ∃ g, ρ g y = y1

def rho (a b : ℂ) : V →ₗ[ℝ] V where
  toFun v := (v.1 * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2)
      + 2 * ((a.re * b.re + a.im * b.im) * v.2.1 - (a.im * b.re - a.re * b.im) * v.2.2),
    2 * (a.re * b.re - a.im * b.im) * v.1 + (a.re ^ 2 - a.im ^ 2) * v.2.1 - 2 * a.re * a.im * v.2.2
      + (b.re ^ 2 - b.im ^ 2) * v.2.1 + 2 * b.re * b.im * v.2.2,
    2 * (a.re * b.im + a.im * b.re) * v.1 + (a.re ^ 2 - a.im ^ 2) * v.2.2 + 2 * a.re * a.im * v.2.1
      + 2 * b.re * b.im * v.2.1 - (b.re ^ 2 - b.im ^ 2) * v.2.2)
  map_add' v x := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

theorem rho_neg (a b : ℂ) : rho (-a) (-b) = rho a b := by
  ext v <;> simp [rho]

theorem rho_mul (a b c d : ℂ) (v : V) :
    rho (a * c + b * star d) (a * d + b * star c) v = rho a b (rho c d v) := by
  ext <;> simp [rho] <;> ring

theorem rho_form (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1) (v x : V) :
    fm (rho a b v) (rho a b x) = fm v x := by
  have h2 : (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) ^ 2 = 1 := by rw [h]; ring
  simp only [fm, rho, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination (v.1 * x.1 - v.2.1 * x.2.1 - v.2.2 * x.2.2) * h2

theorem rho_det (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1) (v x y : V) :
    dd (rho a b v) (rho a b x) (rho a b y) = dd v x y := by
  have h2 : (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) ^ 3 = 1 := by rw [h]; ring
  have key : dd (rho a b v) (rho a b x) (rho a b y) =
      (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) ^ 3 * dd v x y := by
    simp only [dd, rho, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [key, h2, one_mul]

theorem rho_pos (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1) (v : V)
    (h0 : 0 < v.1) (h1 : 0 ≤ fm v v) : 0 < (rho a b v).1 := by
  simp only [fm] at h1
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk]
  set A := a.re ^ 2 + a.im ^ 2 with hA
  set B := b.re ^ 2 + b.im ^ 2 with hB
  set m := (a.re * b.re + a.im * b.im) * v.2.1 - (a.im * b.re - a.re * b.im) * v.2.2 with hm
  have hB0 : 0 ≤ B := by positivity
  have h2 : m ^ 2 ≤ (A * B) * (v.1 ^ 2) := by
    have h3 : m ^ 2 ≤ (A * B) * (v.2.1 ^ 2 + v.2.2 ^ 2) := by
      have : (A * B) * (v.2.1 ^ 2 + v.2.2 ^ 2) - m ^ 2 =
        ((a.re * b.re + a.im * b.im) * v.2.2 + (a.im * b.re - a.re * b.im) * v.2.1) ^ 2 := by
        rw [hA, hB, hm]; ring
      nlinarith [sq_nonneg ((a.re * b.re + a.im * b.im) * v.2.2 + (a.im * b.re - a.re * b.im) * v.2.1)]
    have h4 : 0 ≤ A * B := by positivity
    nlinarith
  have h5 : (2 * m) ^ 2 < (v.1 * (A + B)) ^ 2 := by
    have e : (v.1 * (A + B)) ^ 2 - 4 * ((A * B) * (v.1 ^ 2)) = v.1 ^ 2 * (A - B) ^ 2 := by ring
    rw [h] at e
    nlinarith [pow_pos h0 2]
  have h6 := abs_lt_of_sq_lt_sq h5 (by positivity)
  have h7 := (abs_lt.1 h6).1
  have : v.1 * (A + b.re ^ 2 + b.im ^ 2) = v.1 * (A + B) := by rw [hB]; ring
  rw [this]; linarith

/-- lift of a disk point to the hyperboloid -/
noncomputable def Yy (z : ℂ) : V :=
  ((1 + Complex.normSq z) / (1 - Complex.normSq z), 2 * z.re / (1 - Complex.normSq z),
    2 * z.im / (1 - Complex.normSq z))

theorem Yy_HH (z : ℂ) (h : Complex.normSq z < 1) : HH (Yy z) := by
  have h1 : 0 < 1 - Complex.normSq z := by linarith
  constructor
  · exact div_pos (by linarith [Complex.normSq_nonneg z]) h1
  · simp only [fm, Yy]
    have h2 := h1.ne'
    have h3 := Complex.normSq_apply z
    set n := Complex.normSq z
    field_simp
    rw [h3]; ring

theorem Yy_surj (y : V) (h : HH y) : ∃ z, Complex.normSq z < 1 ∧ Yy z = y := by
  obtain ⟨h0, h1⟩ := h
  simp only [fm] at h1
  have h2 : 0 < y.1 + 1 := by linarith
  have hn : Complex.normSq ⟨y.2.1 / (y.1 + 1), y.2.2 / (y.1 + 1)⟩ = (y.1 - 1) / (y.1 + 1) := by
    rw [Complex.normSq_apply]
    field_simp
    nlinarith
  have h3 : 1 - (y.1 - 1) / (y.1 + 1) = 2 / (y.1 + 1) := by field_simp; ring
  refine ⟨⟨y.2.1 / (y.1 + 1), y.2.2 / (y.1 + 1)⟩, ?_, ?_⟩
  · rw [hn, div_lt_one h2]; linarith
  · simp only [Yy, hn, h3]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp
    · simp only; field_simp

theorem Yy_inj {z z' : ℂ} (h : Complex.normSq z < 1) (h' : Complex.normSq z' < 1)
    (he : Yy z = Yy z') : z = z' := by
  have h1 : 0 < 1 - Complex.normSq z := by linarith
  have h2 : 0 < 1 - Complex.normSq z' := by linarith
  simp only [Yy, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3⟩ := he
  have e4 : Complex.normSq z = Complex.normSq z' := by
    rw [div_eq_div_iff h1.ne' h2.ne'] at e1; nlinarith
  rw [e4, div_left_inj' h2.ne'] at e2 e3
  exact Complex.ext (by linarith) (by linarith)

theorem den_ne (a b z : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1)
    (hz : Complex.normSq z < 1) : star b * z + star a ≠ 0 := by
  intro h0
  have h1 : star b * z = - star a := by linear_combination h0
  have h2 := congrArg Complex.normSq h1
  rw [Complex.normSq_mul, Complex.normSq_neg] at h2
  simp only [Complex.star_def, Complex.normSq_conj] at h2
  rw [Complex.normSq_apply b, Complex.normSq_apply a] at h2
  nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im, Complex.normSq_nonneg z]

theorem Yy_act (a b z : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1)
    (hz : Complex.normSq z < 1) :
    Complex.normSq ((a * z + b) / (star b * z + star a)) < 1 ∧
    Yy ((a * z + b) / (star b * z + star a)) = rho a b (Yy z) := by
  have hd := den_ne a b z h hz
  set d := star b * z + star a with hdd
  have hD : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
  have h1 : 0 < 1 - Complex.normSq z := by linarith
  have hdiff : Complex.normSq d - Complex.normSq (a * z + b) = 1 - Complex.normSq z := by
    have : Complex.normSq d - Complex.normSq (a * z + b) =
        (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) * (1 - Complex.normSq z) := by
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [this, h, one_mul]
  have hns : Complex.normSq ((a * z + b) / d) = Complex.normSq (a * z + b) / Complex.normSq d :=
    Complex.normSq_div _ _
  have h2 : 1 - Complex.normSq ((a * z + b) / d) = (1 - Complex.normSq z) / Complex.normSq d := by
    rw [hns, ← hdiff]; field_simp
  have h3 : 1 + Complex.normSq ((a * z + b) / d) =
      (Complex.normSq d + Complex.normSq (a * z + b)) / Complex.normSq d := by
    rw [hns]; field_simp
  have hre : ((a * z + b) / d).re = ((a * z + b) * star d).re / Complex.normSq d := by
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have him : ((a * z + b) / d).im = ((a * z + b) * star d).im / Complex.normSq d := by
    rw [Complex.div_im]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  constructor
  · have : 0 < (1 - Complex.normSq z) / Complex.normSq d := div_pos h1 hD
    linarith
  · simp only [Yy, h2, h3, hre, him, rho, LinearMap.coe_mk, AddHom.coe_mk]
    have hD' := hD.ne'
    have h1' := h1.ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      field_simp
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only
      field_simp
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only
      field_simp
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

theorem mk_eq_sign (u v : SL2) (h : (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) = QuotientGroup.mk v) :
    (u.1 0 0 = v.1 0 0 ∧ u.1 0 1 = v.1 0 1) ∨ (u.1 0 0 = - v.1 0 0 ∧ u.1 0 1 = - v.1 0 1) := by
  rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, hr, hr2⟩ := h
  have h2 : v.1 = u.1 * Matrix.scalar (Fin 2) r := by
    rw [hr2, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  have h3 : v.1 0 0 = u.1 0 0 * r := by
    rw [h2]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  have h4 : v.1 0 1 = u.1 0 1 * r := by
    rw [h2]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  simp only [Fintype.card_fin] at hr
  have h5 : (r - 1) * (r + 1) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h5 with h | h
  · left; rw [h3, h4, sub_eq_zero.1 h]; simp
  · right; rw [h3, h4, eq_neg_of_add_eq_zero_left h]; simp

theorem mk_neg_eq (u v : SL2) (h0 : u.1 0 0 = v.1 0 0 ∧ u.1 0 1 = v.1 0 1 ∧ u.1 1 0 = v.1 1 0 ∧ u.1 1 1 = v.1 1 1) :
    u = v := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0]

theorem mkAct (Γ : Subgroup (SL2 ⧸ Subgroup.center SL2))
    (hsu : ∀ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ → u.1 1 0 = star (u.1 0 1) ∧ u.1 1 1 = star (u.1 0 0))
    (hw2 : ∀ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ → ∃ v : SL2, (QuotientGroup.mk v : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧
      v.1 0 0 = u.1 0 0 ∧ v.1 0 1 = -u.1 0 1 ∧ v.1 1 0 = -u.1 1 0 ∧ v.1 1 1 = u.1 1 1)
    (htf : ∀ g ∈ Γ, g ≠ 1 → ¬ IsOfFinOrder g)
    (hdisc : ∀ M : ℝ, Set.Finite { u : SL2 | (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ Complex.normSq (u.1 0 0) ≤ M })
    (hco : ∃ R : ℝ, R < 1 ∧ ∀ z : ℂ, Complex.normSq z < 1 →
      ∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧
        Complex.normSq ((u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)) ≤ R)
    (hfix : ∃ z₁ : ℂ, Complex.normSq z₁ < 1 ∧
      (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z₁ + u.1 0 1) / (u.1 1 0 * z₁ + u.1 1 1) = -z₁) ∧
      (¬ ∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z₁ + u.1 0 1) / (u.1 1 0 * z₁ + u.1 1 1) = 0) ∧
      ∀ z : ℂ, Complex.normSq z < 1 →
        (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = -z) →
        (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = 0) ∨
        (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = z₁)) :
    Nonempty (Act Γ) := by
  classical
  let r : Γ → SL2 := fun g => Quotient.out g.1
  have hr : ∀ g : Γ, (QuotientGroup.mk (r g) : SL2 ⧸ Subgroup.center SL2) = g.1 := fun g => Quotient.out_eq' g.1
  have hrm : ∀ g : Γ, (QuotientGroup.mk (r g) : SL2 ⧸ Subgroup.center SL2) ∈ Γ := fun g => by rw [hr]; exact g.2
  have hdet : ∀ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ →
      (u.1 0 0).re ^ 2 + (u.1 0 0).im ^ 2 - ((u.1 0 1).re ^ 2 + (u.1 0 1).im ^ 2) = 1 := by
    intro u hu
    have h1 := u.2
    rw [Matrix.det_fin_two, (hsu u hu).1, (hsu u hu).2] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at h2
    linarith
  let ρ : Γ → V →ₗ[ℝ] V := fun g => rho ((r g).1 0 0) ((r g).1 0 1)
  have hρ : ∀ (g : Γ) (u : SL2), (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) = g.1 →
      ρ g = rho (u.1 0 0) (u.1 0 1) := by
    intro g u hu
    rcases mk_eq_sign (r g) u (by rw [hr, hu]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [ρ, h1, h2]
    · simp only [ρ, h1, h2]; exact rho_neg _ _
  have hact : ∀ (g : Γ) (u : SL2), (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) = g.1 → ∀ z, Complex.normSq z < 1 →
      Complex.normSq ((u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)) < 1 ∧
      Yy ((u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)) = ρ g (Yy z) := by
    intro g u hu z hz
    have hu' : (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ := by rw [hu]; exact g.2
    rw [hρ g u hu, (hsu u hu').1, (hsu u hu').2]
    exact Yy_act _ _ z (hdet u hu') hz
  have hmul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v) := by
    intro g h v
    rw [hρ (g * h) (r g * r h) (by rw [QuotientGroup.mk_mul, hr, hr]; rfl)]
    simp only [ρ]
    rw [← rho_mul]
    have e1 := (hsu _ (hrm h)).1
    have e2 := (hsu _ (hrm h)).2
    rw [← e1, ← e2]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hone : ∀ v, ρ 1 v = v := by
    intro v
    rw [hρ 1 1 rfl]
    ext <;> simp [rho]
  have hYneg : ∀ z, Yy (-z) = Jj (Yy z) := by
    intro z; simp [Yy, Jj, neg_div]
  have hY0 : Yy 0 = e0 := by simp [Yy, e0]
  have hform : ∀ g v x, fm (ρ g v) (ρ g x) = fm v x := fun g v x => rho_form _ _ (hdet _ (hrm g)) v x
  have hwex : ∀ g : Γ, ∃ g' : Γ, ∀ v, ρ g' v = Jj (ρ g (Jj v)) := by
    intro g
    obtain ⟨v, hv, h1, h2, h3, h4⟩ := hw2 (r g) (hrm g)
    refine ⟨⟨_, hv⟩, fun x => ?_⟩
    rw [hρ ⟨_, hv⟩ v rfl, h1, h2]
    simp only [ρ, rho, Jj, LinearMap.coe_mk, AddHom.coe_mk, Complex.neg_re, Complex.neg_im]
    ext <;> simp only <;> ring
  choose w hw using hwex
  have horb : ∀ z z', Complex.normSq z < 1 → Complex.normSq z' < 1 →
      ((∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧
        (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = z') ↔ ∃ g, ρ g (Yy z) = Yy z') := by
    intro z z' hz hz'
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [← (hact ⟨_, hu⟩ u rfl z hz).2, h]
    · rintro ⟨g, hg⟩
      refine ⟨r g, hrm g, ?_⟩
      have := hact g (r g) (hr g) z hz
      exact Yy_inj this.1 hz' (by rw [this.2, hg])
  refine ⟨{ ρ := ρ, mul := hmul, one := hone, form := hform,
            det := fun g v x y => rho_det _ _ (hdet _ (hrm g)) v x y,
            pos := fun g v => rho_pos _ _ (hdet _ (hrm g)) v,
            fin := ?_, tf := ?_, w := w, hw := hw, bdd := ?_, fix := ?_ }⟩
  · intro M
    have h1 := hdisc M
    apply Set.Finite.of_finite_image (f := r)
    · apply h1.subset
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨hrm g, ?_⟩
      have hg' : (ρ g e0).1 ≤ M := hg
      simp only [ρ, rho, e0, LinearMap.coe_mk, AddHom.coe_mk] at hg'
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg ((r g).1 0 1).re, sq_nonneg ((r g).1 0 1).im]
    · intro a _ b _ hab
      apply Subtype.ext
      rw [← hr a, ← hr b, hab]
  · intro g hg hfo
    apply htf g.1 g.2 (fun h => hg (Subtype.ext h))
    exact Γ.subtype.isOfFinOrder hfo
  · obtain ⟨R, hR1, hR⟩ := hco
    refine ⟨max 0 (4 * R / (1 + R) ^ 2), le_max_left _ _, ?_, ?_⟩
    · obtain ⟨u, _, hu⟩ := hR 0 (by simp)
      have hR0 : 0 ≤ R := le_trans (Complex.normSq_nonneg _) hu
      apply max_lt one_pos
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_neg (show R - 1 < 0 by linarith)]
    · intro y hy1 hy2 hP
      obtain ⟨u0, _, hu0⟩ := hR 0 (by simp)
      have hR0 : 0 ≤ R := le_trans (Complex.normSq_nonneg _) hu0
      apply le_trans _ (le_max_right _ _)
      -- normalise
      set q := y.2.1 ^ 2 + y.2.2 ^ 2 with hq
      have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.2 (by linarith)
      have hs2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
      set s := Real.sqrt (1 - q)
      have hH : HH (s⁻¹ • y) := by
        constructor
        · simp only [Prod.smul_fst, smul_eq_mul, hy1]; positivity
        · simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hy1]
          field_simp
          rw [hs2, hq]; ring
      obtain ⟨z, hz, hYz⟩ := Yy_surj _ hH
      obtain ⟨u, hu, huR⟩ := hR z hz
      have h1 := hact ⟨_, hu⟩ u rfl z hz
      set z' := (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)
      have h2 : (Yy z).1 ≤ (Yy z').1 := by
        rw [h1.2]
        have h3 := hP (⟨_, hu⟩⁻¹ : Γ)
        have h4 : fm (Yy z) (ρ (⟨_, hu⟩⁻¹ : Γ) e0) = (ρ ⟨_, hu⟩ (Yy z)).1 := by
          rw [← hform ⟨_, hu⟩, ← hmul, mul_inv_cancel, hone]
          simp [fm, e0]
        rw [← h4, hYz]
        have h5 : fm (s⁻¹ • y) (ρ (⟨_, hu⟩⁻¹ : Γ) e0) = s⁻¹ * fm y (ρ (⟨_, hu⟩⁻¹ : Γ) e0) := by
          simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [h5]
        simp only [Prod.smul_fst, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have h3 : (Yy z').1 ≤ (1 + R) / (1 - R) := by
        simp only [Yy]
        have := Complex.normSq_nonneg z'
        rw [div_le_div_iff₀ (by linarith [h1.1]) (by linarith)]
        nlinarith
      have h4 : (Yy z).1 = s⁻¹ := by rw [hYz]; simp [hy1]
      rw [h4] at h2
      have h5 : s⁻¹ ≤ (1 + R) / (1 - R) := h2.trans h3
      have h6 : (1 - R) ≤ (1 + R) * s := by
        rw [inv_eq_one_div, div_le_div_iff₀ hs (by linarith)] at h5
        linarith
      have h7 : (1 - R) ^ 2 ≤ (1 + R) ^ 2 * (1 - q) := by
        rw [← hs2, ← mul_pow]
        exact pow_le_pow_left₀ (by linarith) h6 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  · obtain ⟨z1, hz1, h1, h2, h3⟩ := hfix
    have n0 : Complex.normSq (0 : ℂ) < 1 := by simp
    refine ⟨Yy z1, Yy_HH z1 hz1, ?_, ?_, ?_⟩
    · rw [← hYneg]; exact (horb z1 (-z1) hz1 (by rwa [Complex.normSq_neg])).1 h1
    · intro g hg
      exact h2 ((horb z1 0 hz1 n0).2 ⟨g, by rw [hY0, hg]⟩)
    · intro y hy hfx
      obtain ⟨z, hz, rfl⟩ := Yy_surj y hy
      rw [← hYneg] at hfx
      rcases h3 z hz ((horb z (-z) hz (by rwa [Complex.normSq_neg])).2 hfx) with h | h
      · left; have := (horb z 0 hz n0).1 h; rwa [hY0] at this
      · right; exact (horb z z1 hz hz1).1 h

section geo
variable {G : Type*} [Group G] (A : Act G)

def Act.X (g : G) : V := A.ρ g e0
def InP (y : V) : Prop := ∀ g, y.1 ≤ fm y (A.X g)

theorem Jj_Jj (v : V) : Jj (Jj v) = v := by simp [Jj]
theorem Jj_e0 : Jj e0 = e0 := by simp [Jj, e0]
theorem fm_J (v x : V) : fm (Jj v) (Jj x) = fm v x := by simp [fm, Jj]
theorem fm_J' (v x : V) : fm (Jj v) x = fm v (Jj x) := by simp [fm, Jj]
theorem fm_e0 (v : V) : fm v e0 = v.1 := by simp [fm, e0]
theorem fm_comm (v x : V) : fm v x = fm x v := by simp only [fm]; ring
theorem HH_J {v : V} (h : HH v) : HH (Jj v) := ⟨h.1, by rw [fm_J]; exact h.2⟩
theorem HH_e0 : HH e0 := by constructor <;> simp [fm, e0]

variable {A}
theorem HH_ρ {v : V} (h : HH v) (g : G) : HH (A.ρ g v) :=
  ⟨A.pos g v h.1 (by rw [h.2]; exact zero_le_one), by rw [A.form]; exact h.2⟩
theorem HH_X (g : G) : HH (A.X g) := HH_ρ HH_e0 g
theorem HH_ge {v : V} (h : HH v) : 1 ≤ v.1 := by
  obtain ⟨h1, h2⟩ := h
  simp only [fm] at h2
  nlinarith [mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]
theorem ρ_inv (g : G) (v : V) : A.ρ g⁻¹ (A.ρ g v) = v := by rw [← A.mul, inv_mul_cancel, A.one]
theorem ρ_inv' (g : G) (v : V) : A.ρ g (A.ρ g⁻¹ v) = v := by rw [← A.mul, mul_inv_cancel, A.one]
theorem ρX (g h : G) : A.ρ g (A.X h) = A.X (g * h) := (A.mul g h e0).symm
theorem X_one : A.X 1 = e0 := A.one e0
theorem fm_move (g : G) (y x : V) : fm (A.ρ g⁻¹ y) x = fm y (A.ρ g x) := by
  rw [← A.form g, ρ_inv']
theorem fm_moveX (g h : G) (y : V) : fm (A.ρ g⁻¹ y) (A.X h) = fm y (A.X (g * h)) := by
  rw [fm_move, ρX]
theorem fst_move (g : G) (y : V) : (A.ρ g⁻¹ y).1 = fm y (A.X g) := by
  rw [← fm_e0, fm_move]; rfl

theorem fm_low {v x : V} (hv : HH v) (hx : HH x) : x.1 ≤ 2 * v.1 * fm v x := by
  have h1 := HH_ge hv
  have h2 := HH_ge hx
  obtain ⟨_, h3⟩ := hv
  obtain ⟨_, h4⟩ := hx
  simp only [fm] at *
  set m := v.2.1 * x.2.1 + v.2.2 * x.2.2 with hm
  have h5 : m ^ 2 ≤ (v.1 ^ 2 - 1) * (x.1 ^ 2 - 1) := by
    have e1 : v.1 ^ 2 - 1 = v.2.1 ^ 2 + v.2.2 ^ 2 := by linarith
    have e2 : x.1 ^ 2 - 1 = x.2.1 ^ 2 + x.2.2 ^ 2 := by linarith
    rw [e1, e2, hm]; nlinarith [sq_nonneg (v.2.1 * x.2.2 - v.2.2 * x.2.1)]
  have h6 : (2 * v.1 * m) ^ 2 ≤ ((2 * v.1 ^ 2 - 1) * x.1) ^ 2 := by
    have e1 : (2 * v.1 * m) ^ 2 ≤ 4 * v.1 ^ 2 * ((v.1 ^ 2 - 1) * (x.1 ^ 2 - 1)) := by
      rw [mul_pow, mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg v.1)]
    have e2 : 0 ≤ v.1 ^ 2 * (v.1 ^ 2 - 1) := by
      apply mul_nonneg (sq_nonneg _); nlinarith
    nlinarith [sq_nonneg x.1]
  have h7 : 0 ≤ (2 * v.1 ^ 2 - 1) * x.1 := by
    apply mul_nonneg <;> nlinarith
  have h8 := abs_le_of_sq_le_sq h6 h7
  have h9 := (le_abs_self _).trans h8
  have : 2 * v.1 * (v.1 * x.1 - v.2.1 * x.2.1 - v.2.2 * x.2.2) = 2 * v.1 ^ 2 * x.1 - 2 * v.1 * m := by
    rw [hm]; ring
  rw [this]; nlinarith

theorem finAt {v : V} (hv : HH v) (M : ℝ) : {g | fm v (A.X g) ≤ M}.Finite := by
  apply (A.fin (2 * v.1 * M)).subset
  intro g hg
  have hg' : fm v (A.X g) ≤ M := hg
  have := fm_low hv (HH_X (A := A) g)
  have h1 : 0 < 2 * v.1 := by linarith [hv.1]
  change (A.X g).1 ≤ _
  exact this.trans (mul_le_mul_of_nonneg_left hg' h1.le)

theorem stab {v : V} (hv : HH v) {g : G} (h : A.ρ g v = v) : g = 1 := by
  by_contra hg
  apply A.tf g hg
  rw [← finite_powers]
  apply (finAt (A := A) hv v.1).subset
  rintro _ ⟨n, rfl⟩
  have h1 : ∀ n : ℕ, A.ρ (g ^ n) v = v := by
    intro n
    induction n with
    | zero => rw [pow_zero, A.one]
    | succ n ih => rw [pow_succ, A.mul, h, ih]
  have h2 := fst_move (A := A) (g ^ n) v
  have h3 : A.ρ (g ^ n)⁻¹ v = v := by conv_lhs => rw [← h1 n]; exact ρ_inv _ _
  rw [h3] at h2
  exact h2.symm.le

theorem X_gt {g : G} (h : g ≠ 1) : 1 < (A.X g).1 := by
  refine lt_of_le_of_ne (HH_ge (HH_X g)) fun h1 => h (stab HH_e0 (A := A) ?_)
  have h2 := (HH_X (A := A) g).2
  simp only [fm] at h2
  rw [← h1] at h2
  have h3 : (A.X g).2.1 = 0 := by nlinarith [mul_self_nonneg (A.X g).2.1, mul_self_nonneg (A.X g).2.2]
  have h4 : (A.X g).2.2 = 0 := by nlinarith [mul_self_nonneg (A.X g).2.1, mul_self_nonneg (A.X g).2.2]
  exact Prod.ext h1.symm (Prod.ext h3 h4)

theorem X_inj {g h : G} (e : A.X g = A.X h) : g = h := by
  have : A.ρ (g⁻¹ * h) e0 = e0 := by
    rw [A.mul]; change A.ρ g⁻¹ (A.X h) = e0; rw [← e]; exact ρ_inv g e0
  exact inv_mul_eq_one.1 (stab HH_e0 this)

variable (A) in
noncomputable def pt (g : G) : ℂ := ⟨(A.X g).2.1 / ((A.X g).1 - 1), (A.X g).2.2 / ((A.X g).1 - 1)⟩
noncomputable def zt (y : V) : ℂ := ⟨y.2.1 / y.1, y.2.2 / y.1⟩

theorem key {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    fm y (A.X g) - y.1 = y.1 * ((A.X g).1 - 1) * (1 - dt (zt y) (pt A g)) := by
  have h1 : (A.X g).1 - 1 ≠ 0 := by have := X_gt (A := A) hg; linarith
  simp only [fm, dt, zt, pt]
  field_simp
  ring

theorem key_pos {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) : 0 < y.1 * ((A.X g).1 - 1) :=
  mul_pos hy (by have := X_gt (A := A) hg; linarith)
theorem key_le {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    dt (zt y) (pt A g) ≤ 1 ↔ y.1 ≤ fm y (A.X g) := by
  have h1 := key hy (A := A) hg
  have h2 := key_pos hy (A := A) hg
  constructor <;> intro h <;> by_contra h3 <;> push Not at h3 <;> nlinarith
theorem key_lt {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    dt (zt y) (pt A g) < 1 ↔ y.1 < fm y (A.X g) := by
  have h1 := key hy (A := A) hg
  have h2 := key_pos hy (A := A) hg
  constructor <;> intro h <;> by_contra h3 <;> push Not at h3 <;> nlinarith
theorem key_eq {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    dt (zt y) (pt A g) = 1 ↔ fm y (A.X g) = y.1 := by
  constructor
  · intro h
    have h1 := (key_le hy (A := A) hg).1 h.le
    have h2 := mt (key_lt hy (A := A) hg).2 (by rw [h]; exact lt_irrefl _)
    exact le_antisymm (not_lt.1 h2) h1
  · intro h
    have h1 := (key_le hy (A := A) hg).2 h.ge
    have h2 := mt (key_lt hy (A := A) hg).1 (by rw [h]; exact lt_irrefl _)
    exact le_antisymm h1 (not_lt.1 h2)

theorem pt_sq {g : G} (hg : g ≠ 1) :
    ((pt A g).re ^ 2 + (pt A g).im ^ 2) * ((A.X g).1 - 1) = (A.X g).1 + 1 := by
  have h1 : (A.X g).1 - 1 ≠ 0 := by have := X_gt (A := A) hg; linarith
  have h2 := (HH_X (A := A) g).2
  simp only [fm] at h2
  simp only [pt]
  field_simp
  linarith

theorem pt_inj {g h : G} (hg : g ≠ 1) (hh : h ≠ 1) (e : pt A g = pt A h) : g = h := by
  have h1 := pt_sq (A := A) hg
  have h2 := pt_sq (A := A) hh
  have h3 := X_gt (A := A) hg
  have h4 := X_gt (A := A) hh
  rw [e] at h1
  have h5 : (A.X g).1 = (A.X h).1 := by
    set q := (pt A h).re ^ 2 + (pt A h).im ^ 2
    have h6 : (q - 1) * ((A.X g).1 - (A.X h).1) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h6 with h | h
    · rw [show q = 1 by linarith] at h1; linarith
    · linarith
  have h7 : (A.X h).1 - 1 ≠ 0 := by linarith
  simp only [pt, h5, Complex.mk.injEq, div_left_inj' h7] at e
  exact X_inj (A := A) (Prod.ext h5 (Prod.ext e.1 e.2))

theorem w_X (g : G) : A.X (A.w g) = Jj (A.X g) := by
  unfold Act.X; rw [A.hw, Jj_e0]
theorem w_ne {g : G} (hg : g ≠ 1) : A.w g ≠ 1 := by
  intro h
  have h1 := X_gt (A := A) hg
  have h2 := w_X (A := A) g
  rw [h, X_one] at h2
  have h3 := congrArg Prod.fst h2
  simp only [Jj, e0] at h3
  linarith
theorem w_pt (g : G) : pt A (A.w g) = - pt A g := by
  simp only [pt, w_X, Jj]
  apply Complex.ext <;> simp [neg_div]
theorem w_w (g : G) : A.w (A.w g) = g := X_inj (A := A) (by rw [w_X, w_X, Jj_Jj])
theorem w_inv (g : G) : A.w g⁻¹ = (A.w g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply stab HH_e0 (A := A)
  rw [A.mul, A.hw, A.hw, Jj_Jj, Jj_e0, ρ_inv, Jj_e0]

theorem lift_zt (z : ℂ) : zt (1, z.re, z.im) = z := by simp [zt]

theorem InP_lift {y : V} (hy : 0 < y.1) : InP A y ↔ ∀ g, g ≠ 1 → dt (zt y) (pt A g) ≤ 1 := by
  constructor
  · intro h g hg; exact (key_le hy hg).2 (h g)
  · intro h g
    by_cases hg : g = 1
    · rw [hg, X_one, fm_e0]
    · exact (key_le hy hg).1 (h g hg)

variable (A) in
/-- a side of the Dirichlet polygon -/
def Side (g : G) : Prop := g ≠ 1 ∧ ∃ y : V, 0 < y.1 ∧ fm y (A.X g) = y.1 ∧
  ∀ h, h ≠ 1 → h ≠ g → y.1 < fm y (A.X h)

theorem Side_inv {g : G} (h : Side A g) : Side A g⁻¹ := by
  obtain ⟨hg, y, h0, h1, h2⟩ := h
  have e : (A.ρ g⁻¹ y).1 = y.1 := by rw [fst_move, h1]
  refine ⟨inv_ne_one.2 hg, A.ρ g⁻¹ y, by rw [e]; exact h0, ?_, ?_⟩
  · rw [fm_moveX, mul_inv_cancel, X_one, fm_e0, e]
  · intro h hh1 hhg
    rw [fm_moveX, e]
    exact h2 _ (fun h3 => hhg (eq_inv_of_mul_eq_one_right h3)) (fun h3 => hh1 (by simpa using h3))

variable (A) in
structure Pol where
  S : Finset ℂ
  K : ∀ y : V, 0 < y.1 → (Kp S (zt y) ↔ InP A y)
  norm : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 < 1
  acS : ∀ y : V, 0 < y.1 → InP A y → ∀ g, g ≠ 1 → fm y (A.X g) = y.1 → pt A g ∈ S
  Sac : ∀ p ∈ S, ∃ g, g ≠ 1 ∧ pt A g = p
  E : ℕ
  hE : 1 ≤ E
  P : Fin (2 * E) → ℂ
  γ : Fin (2 * E) → G
  γ1 : ∀ k, γ k ≠ 1
  Pγ : ∀ k, pt A (γ k) = P k
  Pinj : Function.Injective P
  sd : ∀ k, Sd S (P k)
  sds : ∀ p, Sd S p → ∃ k, P k = p
  side : ∀ k, Side A (γ k)
  sides : ∀ g, Side A g → ∃ k, γ k = g
  anti : ∀ k : Fin (2 * E), P ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩ = - P k
  fl : ∀ k : Fin (2 * E), ∃ z, Fl S (P k) (P ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩) z
  cont : ∀ z k l, k < l → 1 < dt z (P k) → 1 < dt z (P l) →
        (∀ i, k ≤ i → i ≤ l → 1 < dt z (P i)) ∨ (∀ i, i ≤ k ∨ l ≤ i → 1 < dt z (P i))
  gen : ∀ z, (∀ k, dt z (P k) ≤ 1) → Kp S z

theorem exPol : Nonempty (Pol A) := by
  classical
  obtain ⟨R, hR0, hR1, hR⟩ := A.bdd
  set r := (1 + R) / 2 with hr
  have hrR : R < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  set N : Finset G := (A.fin ((1 + r) / (1 - r))).toFinset.filter (fun g => g ≠ 1) with hN
  have memN : ∀ g, g ∈ N ↔ (A.X g).1 ≤ (1 + r) / (1 - r) ∧ g ≠ 1 := by
    intro g; rw [hN, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
  set S : Finset ℂ := N.image (pt A) with hS
  have hout : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ r → ∀ g, g ≠ 1 → g ∉ N → dt z (pt A g) < 1 := by
    intro z hz g hg hgN
    have h1 : (1 + r) / (1 - r) < (A.X g).1 := by
      by_contra h; push Not at h; exact hgN ((memN g).2 ⟨h, hg⟩)
    rw [div_lt_iff₀ (by linarith)] at h1
    have h2 := pt_sq (A := A) hg
    have h3 := X_gt (A := A) hg
    set q := (pt A g).re ^ 2 + (pt A g).im ^ 2 with hq
    have h4 : r * q < 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (A.X g).1 - 1)]
    have h5 : dt z (pt A g) ^ 2 < 1 := by
      have : dt z (pt A g) ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * q := by
        simp only [dt, hq]; nlinarith [sq_nonneg (z.re * (pt A g).im - z.im * (pt A g).re)]
      have hq0 : 0 ≤ q := by positivity
      nlinarith
    nlinarith
  have hin : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ r → Kp S z → InP A (1, z.re, z.im) := by
    intro z hz hK
    rw [InP_lift (by norm_num), lift_zt]
    intro g hg
    by_cases hgN : g ∈ N
    · exact hK _ (Finset.mem_image_of_mem _ hgN)
    · exact (hout z hz g hg hgN).le
  have hbd : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ r → Kp S z → z.re ^ 2 + z.im ^ 2 ≤ R := by
    intro z hz hK
    exact hR (1, z.re, z.im) rfl (by simp only; linarith) (hin z hz hK)
  have hnorm : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 ≤ R := by
    intro z hK
    by_cases hz : z.re ^ 2 + z.im ^ 2 ≤ r
    · exact hbd z hz hK
    · exfalso
      push Not at hz
      set n := z.re ^ 2 + z.im ^ 2 with hn
      have hn0 : 0 < n := by linarith
      set t := Real.sqrt (r / n) with ht
      have ht2 : t ^ 2 = r / n := Real.sq_sqrt (by positivity)
      have ht0 : 0 ≤ t := Real.sqrt_nonneg _
      have ht1 : t ≤ 1 := by
        exact Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow, div_le_one hn0]; exact hz.le⟩
      have hre : ((t : ℂ) * z).re = t * z.re := by simp
      have him : ((t : ℂ) * z).im = t * z.im := by simp
      have hsq : ((t : ℂ) * z).re ^ 2 + ((t : ℂ) * z).im ^ 2 = r := by
        rw [hre, him]
        have : (t * z.re) ^ 2 + (t * z.im) ^ 2 = t ^ 2 * n := by rw [hn]; ring
        rw [this, ht2]; field_simp
      have hK' : Kp S ((t : ℂ) * z) := by
        intro p hp
        have h1 := hK p hp
        have : dt ((t : ℂ) * z) p = t * dt z p := by simp only [dt, hre, him]; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
      have := hbd _ hsq.le hK'
      linarith
  have hneg : ∀ p ∈ S, -p ∈ S := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    rw [← w_pt]
    apply Finset.mem_image_of_mem
    rw [memN] at hg ⊢
    refine ⟨?_, w_ne hg.2⟩
    rw [w_X]; exact hg.1
  have hK : ∀ y : V, 0 < y.1 → (Kp S (zt y) ↔ InP A y) := by
    intro y hy
    constructor
    · intro h
      have h1 := hin _ (by linarith [hnorm _ h]) h
      rw [InP_lift (by norm_num), lift_zt] at h1
      exact (InP_lift hy).2 h1
    · intro h p hp
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
      exact (InP_lift hy).1 h g ((memN g).1 hg).2
  have hac : ∀ y : V, 0 < y.1 → InP A y → ∀ g, g ≠ 1 → fm y (A.X g) = y.1 → pt A g ∈ S := by
    intro y hy hP g hg h
    apply Finset.mem_image_of_mem
    by_contra hgN
    have h1 := hout (zt y) (by linarith [hnorm _ ((hK y hy).2 hP)]) g hg hgN
    rw [(key_eq hy hg).2 h] at h1
    exact lt_irrefl _ h1
  have hside1 : ∀ g, Side A g → Sd S (pt A g) := by
    rintro g ⟨hg, y, h0, h1, h2⟩
    have hP : InP A y := by
      intro h
      by_cases hh : h = 1
      · rw [hh, X_one, fm_e0]
      by_cases hh2 : h = g
      · rw [hh2, h1]
      exact (h2 h hh hh2).le
    refine ⟨hac y h0 hP g hg h1, zt y, (key_eq h0 hg).2 h1, ?_⟩
    intro q hq hqg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hq
    have hh1 := ((memN h).1 hh).2
    exact (key_lt h0 hh1).2 (h2 h hh1 (fun e => hqg (by rw [e])))
  have hside2 : ∀ g, g ≠ 1 → Sd S (pt A g) → Side A g := by
    rintro g hg ⟨_, z, h1, h2⟩
    have hK' : Kp S z := by
      intro q hq
      by_cases h : q = pt A g
      · rw [h, h1]
      · exact (h2 q hq h).le
    refine ⟨hg, (1, z.re, z.im), by norm_num, ?_, ?_⟩
    · rw [← key_eq (by norm_num) hg, lift_zt, h1]
    · intro h hh1 hhg
      rw [← key_lt (by norm_num) hh1, lift_zt]
      by_cases hhN : h ∈ N
      · exact h2 _ (Finset.mem_image_of_mem _ hhN) (fun e => hhg (pt_inj hh1 hg e))
      · exact hout z (by linarith [hnorm z hK']) h hh1 hhN
  obtain ⟨E, hE, P, hPinj, hPS, hsurj, hanti, hfl, hcont, hgen⟩ :=
    polygon S (fun z hz => lt_of_le_of_lt (hnorm z hz) hR1) hneg
  have hex : ∀ k, ∃ g, g ≠ 1 ∧ pt A g = P k := by
    intro k
    obtain ⟨g, hg, h⟩ := Finset.mem_image.1 (hPS k).1
    exact ⟨g, ((memN g).1 hg).2, h⟩
  choose γ hγ1 hγP using hex
  exact ⟨{ S := S, K := hK, norm := fun z hz => lt_of_le_of_lt (hnorm z hz) hR1, acS := hac,
           Sac := fun p hp => by
            obtain ⟨g, hg, h⟩ := Finset.mem_image.1 hp
            exact ⟨g, ((memN g).1 hg).2, h⟩
           E := E, hE := hE, P := P, γ := γ, γ1 := hγ1, Pγ := hγP, Pinj := hPinj, sd := hPS, sds := hsurj
           side := fun k => hside2 _ (hγ1 k) (by rw [hγP]; exact hPS k)
           sides := fun g hg => by
            obtain ⟨k, hk⟩ := hsurj _ (hside1 g hg)
            exact ⟨k, pt_inj (hγ1 k) hg.1 (by rw [hγP, hk])⟩
           anti := hanti, fl := hfl, cont := hcont, gen := hgen }⟩

theorem Fl_unique (S : Finset ℂ) {p q q' z z' : ℂ} (h : Fl S p q z) (h' : Fl S p q' z')
    (hq : Sd S q) (hq' : Sd S q') : q = q' := by
  have c1 := h.2.2.2.2.2.1
  have c2 := h'.2.2.2.2.2.1
  rcases lt_trichotomy (cr q q') 0 with h1 | h1 | h1
  · exact (no_between S h hq' c2 (by simp only [cr] at *; linarith)).elim
  · by_contra hne
    have h2 : cr q' q = 0 := by simp only [cr] at *; linarith
    obtain ⟨hqS, x, hx, hx2⟩ := hq
    obtain ⟨hqS', x', hx', hx2'⟩ := hq'
    have e1 := cr_comb p q q' x
    have e2 := cr_comb p q q' x'
    have l1 := hx2 q' hqS' (Ne.symm hne)
    have l2 := hx2' q hqS hne
    rw [h2, hx] at e1
    rw [h2, hx'] at e2
    nlinarith [mul_lt_mul_of_pos_left l1 c1, mul_lt_mul_of_pos_left l2 c2]
  · exact (no_between S h' hq c1 h1).elim

theorem normalise {y : V} (h0 : 0 < y.1) (h1 : 0 < fm y y) : ∃ c : ℝ, 0 < c ∧ HH (c • y) := by
  have hs : 0 < Real.sqrt (fm y y) := Real.sqrt_pos.2 h1
  have hs2 : Real.sqrt (fm y y) ^ 2 = fm y y := Real.sq_sqrt h1.le
  refine ⟨(Real.sqrt (fm y y))⁻¹, by positivity, ?_, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]; positivity
  · have : fm ((Real.sqrt (fm y y))⁻¹ • y) ((Real.sqrt (fm y y))⁻¹ • y) =
        ((Real.sqrt (fm y y)) ^ 2)⁻¹ * fm y y := by
      simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, hs2, inv_mul_cancel₀ h1.ne']

theorem fm_smul (c : ℝ) (y x : V) : fm (c • y) x = c * fm y x := by
  simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem fm_add (y y' x : V) : fm (y + y') x = fm y x + fm y' x := by
  simp only [fm, Prod.fst_add, Prod.snd_add]; ring
theorem fm_sub (y x x' : V) : fm y (x - x') = fm y x - fm y x' := by
  simp only [fm, Prod.fst_sub, Prod.snd_sub]; ring
theorem zt_smul {c : ℝ} (hc : 0 < c) (y : V) : zt (c • y) = zt y := by
  have := hc.ne'
  simp only [zt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  apply Complex.ext
  · exact mul_div_mul_left _ _ this
  · exact mul_div_mul_left _ _ this

theorem HH_zt {v v' : V} (h : HH v) (h' : HH v') (e : zt v = zt v') : v = v' := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h0', h1'⟩ := h'
  simp only [zt, Complex.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  rw [div_eq_div_iff h0.ne' h0'.ne'] at e1 e2
  simp only [fm] at h1 h1'
  have h2 : v.1 ^ 2 = v'.1 ^ 2 := by
    have a1 : (v.2.1 * v'.1) ^ 2 = (v'.2.1 * v.1) ^ 2 := by rw [e1]
    have a2 : (v.2.2 * v'.1) ^ 2 = (v'.2.2 * v.1) ^ 2 := by rw [e2]
    linear_combination (v'.1 ^ 2) * h1 - (v.1 ^ 2) * h1' + a1 + a2
  have h3 : v.1 = v'.1 := by nlinarith
  rw [h3] at e1 e2
  exact Prod.ext h3 (Prod.ext (mul_right_cancel₀ h0'.ne' e1) (mul_right_cancel₀ h0'.ne' e2))

theorem crd {u : V} {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (h1 : fm u (A.X a) = u.1)
    (h2 : fm u (A.X b) = u.1) :
    u.1 * dd u (A.X a - e0) (A.X b - e0) =
      fm u u * ((A.X a).1 - 1) * ((A.X b).1 - 1) * cr (pt A a) (pt A b) := by
  have h3 : (A.X a).1 - 1 ≠ 0 := by have := X_gt (A := A) ha; linarith
  have h4 : (A.X b).1 - 1 ≠ 0 := by have := X_gt (A := A) hb; linarith
  have h5 : fm u u * ((A.X a).1 - 1) * ((A.X b).1 - 1) * cr (pt A a) (pt A b) =
      fm u u * ((A.X a).2.1 * (A.X b).2.2 - (A.X a).2.2 * (A.X b).2.1) := by
    simp only [cr, pt]; field_simp
  rw [h5]
  simp only [fm, dd, e0, Prod.fst_sub, Prod.snd_sub] at *
  linear_combination (-(u.2.1 * ((A.X b).2.2 - 0)) + u.2.2 * ((A.X b).2.1 - 0)) * h1 +
    ((u.2.1 * ((A.X a).2.2 - 0)) - u.2.2 * ((A.X a).2.1 - 0)) * h2

variable (L : Pol A)

def Pol.nx (k : Fin (2 * L.E)) : Fin (2 * L.E) :=
  ⟨(k.1 + 1) % (2 * L.E), Nat.mod_lt _ (by have := L.hE; omega)⟩
def Pol.an (k : Fin (2 * L.E)) : Fin (2 * L.E) :=
  ⟨(k.1 + L.E) % (2 * L.E), Nat.mod_lt _ (by have := L.hE; omega)⟩
noncomputable def Pol.sp (k : Fin (2 * L.E)) : Fin (2 * L.E) :=
  (L.sides _ (Side_inv (L.side k))).choose
theorem γsp (k) : L.γ (L.sp k) = (L.γ k)⁻¹ := (L.sides _ (Side_inv (L.side k))).choose_spec
noncomputable def Pol.σ (k : Fin (2 * L.E)) : Fin (2 * L.E) := L.nx (L.sp k)

theorem γinj : Function.Injective L.γ := fun a b h => L.Pinj (by rw [← L.Pγ, ← L.Pγ, h])
theorem sp_sp (k) : L.sp (L.sp k) = k := γinj L (by rw [γsp, γsp, inv_inv])
theorem nx_surj : Function.Surjective L.nx := by
  intro j
  have hE := L.hE
  by_cases hj : j.1 = 0
  · refine ⟨⟨2 * L.E - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [Pol.nx, hj]
    rw [show 2 * L.E - 1 + 1 = 2 * L.E by omega, Nat.mod_self]
  · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
    apply Fin.ext
    simp only [Pol.nx]
    rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
theorem nx_inj : Function.Injective L.nx := Finite.injective_iff_surjective.2 (nx_surj L)
theorem an_an (k) : L.an (L.an k) = k := by
  apply Fin.ext
  simp only [Pol.an]
  rw [Nat.mod_add_mod, show k.1 + L.E + L.E = k.1 + 2 * L.E by ring, Nat.add_mod_right,
    Nat.mod_eq_of_lt k.2]
theorem nx_an (k) : L.nx (L.an k) = L.an (L.nx k) := by
  apply Fin.ext
  simp only [Pol.an, Pol.nx]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; ring
theorem P_an (k) : L.P (L.an k) = - L.P k := L.anti k
theorem γan (k) : L.γ (L.an k) = A.w (L.γ k) :=
  pt_inj (L.γ1 _) (w_ne (L.γ1 k)) (by rw [L.Pγ, w_pt, L.Pγ, P_an])
theorem sp_an (k) : L.sp (L.an k) = L.an (L.sp k) :=
  γinj L (by rw [γsp, γan, γan, γsp, w_inv])
theorem σinj : Function.Injective L.σ := (nx_inj L).comp fun a b h => by
  rw [← sp_sp L a, h, sp_sp]

theorem crp (k) : 0 < cr (L.P k) (L.P (L.nx k)) := by
  obtain ⟨z, hz⟩ := L.fl k; exact hz.2.2.2.2.2.1

def Vx (k : Fin (2 * L.E)) (v : V) : Prop :=
  HH v ∧ InP A v ∧ fm v (A.X (L.γ k)) = v.1 ∧ fm v (A.X (L.γ (L.nx k))) = v.1 ∧
    ∀ h, h ≠ 1 → fm v (A.X h) = v.1 → 0 ≤ cr (L.P k) (pt A h) ∧ 0 ≤ cr (pt A h) (L.P (L.nx k))

theorem ofFl {k} {v : V} (hv : HH v) (hf : Fl L.S (L.P k) (L.P (L.nx k)) (zt v)) : Vx L k v := by
  have hP := (L.K v hv.1).1 hf.2.2.1
  refine ⟨hv, hP, ?_, ?_, ?_⟩
  · rw [← key_eq hv.1 (L.γ1 k), L.Pγ]; exact hf.2.2.2.1
  · rw [← key_eq hv.1 (L.γ1 _), L.Pγ]; exact hf.2.2.2.2.1
  · intro h hh h1
    exact hf.2.2.2.2.2.2 _ (L.acS v hv.1 hP h hh h1) ((key_eq hv.1 hh).2 h1)

theorem exVx (k) : ∃ v, Vx L k v := by
  obtain ⟨z, hz⟩ := L.fl k
  have h1 := L.norm z hz.2.2.1
  obtain ⟨c, hc, hH⟩ := normalise (y := (1, z.re, z.im)) (by norm_num) (by simp only [fm]; linarith)
  refine ⟨_, ofFl L hH ?_⟩
  rw [zt_smul hc, lift_zt]; exact hz

theorem Vx_unique {k} {v v' : V} (h : Vx L k v) (h' : Vx L k v') : v = v' := by
  apply HH_zt h.1 h'.1
  have a1 := (key_eq h.1.1 (L.γ1 _)).2 h.2.2.1
  have a2 := (key_eq h.1.1 (L.γ1 _)).2 h.2.2.2.1
  have b1 := (key_eq h'.1.1 (L.γ1 _)).2 h'.2.2.1
  have b2 := (key_eq h'.1.1 (L.γ1 _)).2 h'.2.2.2.1
  rw [L.Pγ] at a1 a2 b1 b2
  have hc := crp L k
  set p := L.P k
  set q := L.P (L.nx k)
  set z := zt v
  set z' := zt v'
  simp only [dt, cr] at *
  apply Complex.ext
  · have : (p.re * q.im - p.im * q.re) * (z.re - z'.re) = 0 := by
      linear_combination q.im * a1 - q.im * b1 - p.im * a2 + p.im * b2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc.ne'
    · linarith
  · have : (p.re * q.im - p.im * q.re) * (z.im - z'.im) = 0 := by
      linear_combination -q.re * a1 + q.re * b1 + p.re * a2 - p.re * b2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc.ne'
    · linarith

theorem Vx_idx {k l} {v : V} (h : Vx L k v) (h' : Vx L l v) : k = l := by
  have h1 := (h.2.2.2.2 _ (L.γ1 l) h'.2.2.1).1
  have h2 := (h'.2.2.2.2 _ (L.γ1 k) h.2.2.1).1
  have a1 := (key_eq h.1.1 (L.γ1 _)).2 h.2.2.1
  have a2 := (key_eq h.1.1 (L.γ1 _)).2 h'.2.2.1
  rw [L.Pγ] at h1 h2 a1 a2
  apply L.Pinj
  apply eq_of_cr a1 a2
  simp only [cr] at *
  linarith

theorem step {k} {v : V} (hv : Vx L k v) :
    Vx L (L.sp (L.nx k)) (A.ρ (L.γ (L.nx k))⁻¹ v) ∧ (A.ρ (L.γ (L.nx k))⁻¹ v).1 = v.1 := by
  set j := L.nx k with hj
  set δ := L.γ j with hδ
  have hδ1 : δ ≠ 1 := L.γ1 j
  have hd1 : δ⁻¹ ≠ 1 := inv_ne_one.2 hδ1
  set u := A.ρ δ⁻¹ v with hu
  have hu1 : u.1 = v.1 := by rw [hu, fst_move]; exact hv.2.2.2.1
  have hmv : ∀ h, fm u (A.X h) = fm v (A.X (δ * h)) := fun h => fm_moveX δ h v
  have hH : HH u := HH_ρ hv.1 _
  have hP : InP A u := by intro h; rw [hmv, hu1]; exact hv.2.1 _
  have hactd : fm u (A.X δ⁻¹) = u.1 := by rw [hmv, mul_inv_cancel, X_one, fm_e0, hu1]
  have hcw : ∀ h, h ≠ 1 → fm u (A.X h) = u.1 → 0 ≤ cr (pt A δ⁻¹) (pt A h) := by
    intro h hh hac
    have h1 := crd hd1 hh hactd hac
    have h2 : dd u (A.X δ⁻¹ - e0) (A.X h - e0) = dd v (A.X (δ * h) - e0) (A.X δ - e0) := by
      have e1 : A.X δ⁻¹ - e0 = A.ρ δ⁻¹ (e0 - A.X δ) := by
        rw [map_sub, ρX, inv_mul_cancel, X_one]; rfl
      have e2 : A.X h - e0 = A.ρ δ⁻¹ (A.X (δ * h) - A.X δ) := by
        rw [map_sub, ρX, ρX, inv_mul_cancel, X_one, inv_mul_cancel_left]
      rw [e1, e2, hu, A.det]
      simp only [dd, Prod.fst_sub, Prod.snd_sub]; ring
    have h3 : 0 ≤ v.1 * dd v (A.X (δ * h) - e0) (A.X δ - e0) := by
      by_cases h4 : δ * h = 1
      · rw [h4, X_one, sub_self]; simp [dd]
      · have hac' : fm v (A.X (δ * h)) = v.1 := by rw [← hmv, hac, hu1]
        rw [crd h4 hδ1 hac' hv.2.2.2.1, hv.1.2]
        have h5 := (hv.2.2.2.2 _ h4 hac').2
        rw [← L.Pγ] at h5
        have h6 := X_gt (A := A) h4
        have h7 := X_gt (A := A) hδ1
        have : 0 ≤ ((A.X (δ * h)).1 - 1) * ((A.X δ).1 - 1) := mul_nonneg (by linarith) (by linarith)
        rw [one_mul]
        exact mul_nonneg this h5
    rw [h2, hu1, hH.2, one_mul] at h1
    rw [h1] at h3
    have h6 := X_gt (A := A) hh
    have h7 := X_gt (A := A) hd1
    have : 0 < ((A.X δ⁻¹).1 - 1) * ((A.X h).1 - 1) := mul_pos (by linarith) (by linarith)
    exact nonneg_of_mul_nonneg_right h3 this
  have hS := L.acS u hH.1 hP
  have hK := (L.K u hH.1).2 hP
  have hda := (key_eq hH.1 hd1).2 hactd
  obtain ⟨q, hqs, hqa, hqm⟩ := ccwmost L.S (zt u) _ hK (hS _ hd1 hactd) hda
  obtain ⟨gq, hgq, hgqp⟩ := L.Sac q hqs.1
  have hnk : L.γ k ≠ δ := by
    intro h
    have h1 := γinj L h
    have := crp L k
    rw [← hj, ← h1] at this
    simp only [cr] at this; linarith
  set t := δ⁻¹ * L.γ k with ht
  have ht1 : t ≠ 1 := fun h => hnk (inv_mul_eq_one.1 h).symm
  have hta : fm u (A.X t) = u.1 := by rw [hmv, ht, mul_inv_cancel_left, hu1]; exact hv.2.2.1
  have htd : t ≠ δ⁻¹ := fun h => L.γ1 k (by simpa [ht] using h)
  have hq0 : 0 ≤ cr (pt A δ⁻¹) q := by
    rw [← hgqp]; apply hcw _ hgq
    rw [← key_eq hH.1 hgq, hgqp, hqa]
  have hqpos : 0 < cr (pt A δ⁻¹) q := by
    refine lt_of_le_of_ne hq0 fun h => ?_
    have e := eq_of_cr hda hqa h.symm
    have hta' := (key_eq hH.1 ht1).2 hta
    have h1 := hqm _ (hS t ht1 hta) hta'
    have h2 := hcw t ht1 hta
    rw [← e] at h1
    apply htd
    apply pt_inj ht1 hd1 (A := A)
    apply eq_of_cr hta' hda
    simp only [cr] at *; linarith
  have hPs : pt A δ⁻¹ = L.P (L.sp j) := by rw [← L.Pγ, γsp]
  have hfl : Fl L.S (L.P (L.sp j)) q (zt u) := by
    rw [← hPs]
    refine ⟨hS _ hd1 hactd, hqs.1, hK, hda, hqa, hqpos, fun r hr hra => ⟨?_, hqm r hr hra⟩⟩
    obtain ⟨g, hg, rfl⟩ := L.Sac r hr
    exact hcw g hg ((key_eq hH.1 hg).1 hra)
  obtain ⟨z', hz'⟩ := L.fl (L.sp j)
  have hq := Fl_unique L.S hfl hz' hqs (L.sd _)
  rw [hq] at hfl
  exact ⟨ofFl L hH hfl, hu1⟩

noncomputable abbrev Pol.c (k : Fin (2 * L.E)) (n : ℕ) : G := cyc L.γ L.σ k n

theorem orb {k} {v : V} (hv : Vx L k v) (n : ℕ) :
    ∃ i, L.nx i = L.σ^[n] (L.nx k) ∧ Vx L i (A.ρ (L.c (L.nx k) n)⁻¹ v) ∧
      (A.ρ (L.c (L.nx k) n)⁻¹ v).1 = v.1 := by
  induction n with
  | zero => exact ⟨k, rfl, by simpa [cyc, A.one] using hv, by simp [cyc, A.one]⟩
  | succ n ih =>
    obtain ⟨i, hi, hv', h1⟩ := ih
    have h2 := step L hv'
    rw [hi, ← A.mul, ← mul_inv_rev] at h2
    refine ⟨L.sp (L.σ^[n] (L.nx k)), ?_, h2.1, h2.2.trans h1⟩
    rw [Function.iterate_succ_apply']; rfl

theorem perpos (k) : 0 < Function.minimalPeriod L.σ k :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((σinj L).mem_periodicPts k)

theorem c_ret {k} {v : V} (hv : Vx L k v) {n : ℕ} (h : L.σ^[n] (L.nx k) = L.nx k) :
    L.c (L.nx k) n = 1 := by
  obtain ⟨i, hi, hv', _⟩ := orb L hv n
  rw [h] at hi
  rw [nx_inj L hi] at hv'
  exact inv_eq_one.1 (stab hv.1 (Vx_unique L hv' hv))

theorem c_per (j) : L.c j (Function.minimalPeriod L.σ j) = 1 := by
  obtain ⟨k, rfl⟩ := nx_surj L j
  obtain ⟨v, hv⟩ := exVx L k
  exact c_ret L hv Function.iterate_minimalPeriod

theorem c_last (k) : L.c (L.nx k) (Function.minimalPeriod L.σ (L.nx k) - 1) = L.γ k := by
  set m := Function.minimalPeriod L.σ (L.nx k) with hm
  have hm0 : 0 < m := perpos L _
  have h1 : L.σ (L.σ^[m - 1] (L.nx k)) = L.nx k := by
    rw [← Function.iterate_succ_apply' L.σ (m - 1) (L.nx k), show (m - 1).succ = m by omega]
    exact Function.iterate_minimalPeriod
  have h2 : L.sp (L.σ^[m - 1] (L.nx k)) = k := nx_inj L h1
  have h3 : L.σ^[m - 1] (L.nx k) = L.sp k := by
    have := congrArg L.sp h2
    rwa [sp_sp] at this
  have h4 := c_per L (L.nx k)
  rw [← hm, show m = m - 1 + 1 by omega] at h4
  simp only [Pol.c, cyc] at h4
  rw [h3, γsp] at h4
  exact mul_inv_eq_one.1 h4

theorem act_c {k} {v : V} (hv : Vx L k v) (n : ℕ) : fm v (A.X (L.c (L.nx k) n)) = v.1 := by
  obtain ⟨i, _, _, h⟩ := orb L hv n
  rwa [fst_move] at h

theorem betw {k} {v : V} (hv : Vx L k v) {c : G} (hc : c ≠ 1) (ha : fm v (A.X c) = v.1) (z : ℂ) :
    (1 < dt z (L.P k) → 1 < dt z (L.P (L.nx k)) → 1 < dt z (pt A c)) ∧
    (1 < dt z (pt A c) → 1 < dt z (L.P k) ∨ 1 < dt z (L.P (L.nx k))) := by
  have a1 := (key_eq hv.1.1 (L.γ1 _)).2 hv.2.2.1
  have a2 := (key_eq hv.1.1 (L.γ1 _)).2 hv.2.2.2.1
  have a3 := (key_eq hv.1.1 hc).2 ha
  rw [L.Pγ] at a1 a2
  have e1 := cr_comb (L.P k) (L.P (L.nx k)) (pt A c) (zt v)
  have e2 := cr_comb (L.P k) (L.P (L.nx k)) (pt A c) z
  have h0 := crp L k
  obtain ⟨h1, h2⟩ := hv.2.2.2.2 c hc ha
  rw [a1, a2, a3] at e1
  constructor
  · intro b1 b2
    by_contra h
    push Not at h
    have c1 := mul_le_mul_of_nonneg_left h h0.le
    have c2 := mul_le_mul_of_nonneg_left b1.le h2
    have c3 := mul_le_mul_of_nonneg_left b2.le h1
    rcases h1.lt_or_eq with h4 | h4
    · have := mul_lt_mul_of_pos_left b2 h4; linarith
    · have h5 : 0 < cr (pt A c) (L.P (L.nx k)) := by linarith
      have := mul_lt_mul_of_pos_left b1 h5; linarith
  · intro b
    by_contra h
    push Not at h
    have c1 := mul_lt_mul_of_pos_left b h0
    have c2 := mul_le_mul_of_nonneg_left h.1 h2
    have c3 := mul_le_mul_of_nonneg_left h.2 h1
    linarith

theorem key_gt {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    1 < dt (zt y) (pt A g) ↔ fm y (A.X g) < y.1 := by
  rw [← not_le, ← not_le, key_le hy hg]

theorem reach {k} {v : V} (hv : Vx L k v) {a : G} (ha : fm v (A.X a) = v.1) :
    ∃ n, L.c (L.nx k) n = a := by
  set C : Set G := {c | ∃ n, L.c (L.nx k) n = c} with hC
  have hfin : C.Finite := by
    apply (finAt (A := A) hv.1 v.1).subset
    rintro _ ⟨n, rfl⟩
    exact (act_c L hv n).le
  obtain ⟨c, ⟨n, hn⟩, hmin⟩ := Set.exists_min_image C (fun c => fm (A.X a) (A.X c)) hfin ⟨1, 0, rfl⟩
  refine ⟨n, ?_⟩
  by_contra hne
  rw [hn] at hne
  obtain ⟨i, hi, hv', h1⟩ := orb L hv n
  rw [hn] at hv' h1
  have hx1 : c⁻¹ * a ≠ 1 := fun h => hne (inv_mul_eq_one.1 h)
  have hxa : fm (A.ρ c⁻¹ v) (A.X (c⁻¹ * a)) = (A.ρ c⁻¹ v).1 := by
    rw [fm_moveX, mul_inv_cancel_left, ha, h1]
  have hXH := HH_X (A := A) (c⁻¹ * a)
  have hgt : 1 < dt (zt (A.X (c⁻¹ * a))) (pt A (c⁻¹ * a)) := by
    rw [key_gt hXH.1 hx1, hXH.2]; exact X_gt hx1
  have hmain : ∀ g, g ≠ 1 → c * g ∈ C → ¬ 1 < dt (zt (A.X (c⁻¹ * a))) (pt A g) := by
    intro g hg hgC h
    rw [key_gt hXH.1 hg, ← ρX, fm_moveX, fst_move] at h
    exact absurd h (not_lt.2 (hmin _ hgC))
  rcases (betw L hv' hx1 hxa _).2 hgt with h | h
  · rw [← L.Pγ] at h
    refine hmain _ (L.γ1 i) ?_ h
    cases n with
    | zero =>
      have : i = k := nx_inj L hi
      refine ⟨Function.minimalPeriod L.σ (L.nx k) - 1, ?_⟩
      rw [c_last, ← hn, this]; simp [cyc]
    | succ n =>
      rw [Function.iterate_succ_apply'] at hi
      have : i = L.sp (L.σ^[n] (L.nx k)) := nx_inj L hi
      refine ⟨n, ?_⟩
      rw [← hn, this, γsp]; simp [cyc]
  · rw [← L.Pγ, hi] at h
    refine hmain _ (L.γ1 _) ⟨n + 1, ?_⟩ h
    rw [← hn]; rfl

theorem vert {k} {n : ℕ} (hn0 : 0 < n) (hn : n < Function.minimalPeriod L.σ (L.nx k)) (z : ℂ)
    (h1 : 1 < dt z (L.P k)) (h2 : 1 < dt z (L.P (L.nx k))) :
    L.c (L.nx k) n ≠ 1 ∧ 1 < dt z (pt A (L.c (L.nx k) n)) := by
  obtain ⟨v, hv⟩ := exVx L k
  have hne : L.c (L.nx k) n ≠ 1 := by
    intro h
    obtain ⟨i, hi, hv', _⟩ := orb L hv n
    rw [h, inv_one, A.one] at hv'
    rw [Vx_idx L hv' hv] at hi
    have := Function.IsPeriodicPt.minimalPeriod_le hn0 (show Function.IsPeriodicPt L.σ n (L.nx k) from hi.symm)
    omega
  exact ⟨hne, (betw L hv hne (act_c L hv n) z).1 h1 h2⟩

theorem countG (A : Act G) : Countable G := by
  have h : (Set.univ : Set G) = ⋃ n : ℕ, {g | (A.ρ g e0).1 ≤ n} := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact exists_nat_ge (A.ρ g e0).1
  rw [← Set.countable_univ_iff, h]
  exact Set.countable_iUnion fun n => (A.fin n).countable

theorem generic (A : Act G) : ∃ y : V, HH y ∧ Function.Injective fun g => fm y (A.X g) := by
  have := countG A
  let bad : G × G → Set ℝ := fun q => {s | q.1 ≠ q.2 ∧ fm (1, s, s ^ 2) (A.X q.1 - A.X q.2) = 0}
  have hbad : ∀ q, (bad q).Countable := by
    rintro ⟨g, h⟩
    by_cases hgh : g = h
    · have : bad (g, h) = ∅ := by
        ext s; simp [bad, hgh]
      rw [this]; exact Set.countable_empty
    · set d := A.X g - A.X h with hd
      have hd0 : d ≠ 0 := fun h0 => hgh (X_inj (A := A) (sub_eq_zero.1 h0))
      let p : Polynomial ℝ := Polynomial.C d.1 - Polynomial.C d.2.1 * Polynomial.X
        - Polynomial.C d.2.2 * Polynomial.X ^ 2
      have hp : p ≠ 0 := by
        intro h0
        apply hd0
        have c0 := congrArg (fun q => Polynomial.eval 0 q) h0
        have c1 := congrArg (fun q => Polynomial.eval 1 q) h0
        have c2 := congrArg (fun q => Polynomial.eval (-1) q) h0
        simp [p] at c0 c1 c2
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simpa using c0
        · simp only [Prod.snd_zero, Prod.fst_zero]; linarith
        · simp only [Prod.snd_zero]; linarith
      apply (Polynomial.finite_setOfPred_isRoot hp).countable.mono
      rintro s ⟨_, hs⟩
      change Polynomial.eval s p = 0
      simp only [fm] at hs
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      rw [← hd] at hs
      linarith
  have hd : Dense (⋃ q, bad q)ᶜ := (Set.countable_iUnion hbad).dense_compl ℝ
  obtain ⟨s, hs, hs2⟩ := hd.exists_mem_open (isOpen_Ioo (a := (0:ℝ)) (b := 1/2)) ⟨1/4, by norm_num, by norm_num⟩
  obtain ⟨c, hc, hH⟩ := normalise (y := (1, s, s ^ 2)) (by norm_num) (by
    simp only [fm]
    have h1 := hs2.1
    have h2 := hs2.2
    have h3 : s ^ 2 < 1 / 4 := by nlinarith
    have h4 : s ^ 2 * s ^ 2 < 1 / 4 := by nlinarith [sq_nonneg s]
    nlinarith)
  refine ⟨_, hH, fun g h hgh => ?_⟩
  by_contra hne
  apply hs
  refine Set.mem_iUnion.2 ⟨(g, h), hne, ?_⟩
  simp only [fm_smul] at hgh
  have := mul_left_cancel₀ hc.ne' hgh
  simp only
  rw [fm_sub, this, sub_self]

theorem presG (L : Pol A) (rels : Set (FreeGroup (Fin (2 * L.E))))
    (hrels : rels = { w | (∃ k : Fin (2 * L.E), w = FreeGroup.of k * FreeGroup.of (L.sp k)) ∨
          (∃ k : Fin (2 * L.E), w = (List.ofFn fun i : Fin (Function.minimalPeriod L.σ k) =>
            FreeGroup.of (L.σ^[i.1] k)).prod) }) :
    Nonempty (G ≃* PresentedGroup rels) := by
  obtain ⟨y, hy, hinj⟩ := generic A
  have hD : ∀ g c, c ≠ 1 → (fm y (A.X (g * c)) < fm y (A.X g) ↔
      1 < dt (zt (A.ρ g⁻¹ y)) (pt A c)) := by
    intro g c hc
    rw [key_gt (HH_ρ hy _).1 hc, fm_moveX, fst_move]
  have hDk : ∀ g k, (fm y (A.X (g * L.γ k)) < fm y (A.X g) ↔
      1 < dt (zt (A.ρ g⁻¹ y)) (L.P k)) := by
    intro g k; rw [hD g _ (L.γ1 k), L.Pγ]
  apply pres L.hE L.sp L.γ L.nx L.σ rfl rfl rels hrels (sp_sp L) L.γ1
    (fun k => by rw [γsp, mul_inv_cancel]) (c_per L) (fun g => fm y (A.X g)) (finAt hy) hinj
  · intro g g' hlt
    by_contra hc
    push Not at hc
    have h1 : InP A (A.ρ g⁻¹ y) := by
      rw [← L.K _ (HH_ρ hy _).1]
      apply L.gen
      intro k
      have := mt (hDk g k).2 (not_lt.2 (hc k))
      exact not_lt.1 this
    have h2 := h1 (g⁻¹ * g')
    rw [fm_moveX, fst_move, mul_inv_cancel_left] at h2
    exact absurd hlt (not_lt.2 h2)
  · intro g k h1 h2 j hj0 hj
    have h3 := vert L hj0 hj _ ((hDk g k).1 h1) ((hDk g _).1 h2)
    exact (hD g _ h3.1).2 h3.2
  · intro g k l hkl h1 h2
    rcases L.cont _ k l hkl ((hDk g k).1 h1) ((hDk g l).1 h2) with h | h
    · exact Or.inl fun i a b => (hDk g i).2 (h i a b)
    · exact Or.inr fun i a => (hDk g i).2 (h i a)

variable (A) in
/-- a point of the polygon that is fixed by the symmetry in the quotient, not the centre -/
def Fx (y : V) : Prop := HH y ∧ InP A y ∧ ∃ h, A.ρ h y = Jj y

variable (A) in
def Et (g : G) (y : V) : Prop := g ≠ 1 ∧ fm y (A.X g) = y.1 ∧ ∀ h, h ≠ 1 → fm y (A.X h) = y.1 → h = g

theorem ac_move {y y' : V} (hP : InP A y) (hP' : InP A y') {g : G} (h : A.ρ g y = y') :
    y'.1 = y.1 ∧ ∀ c, fm y' (A.X c) = fm y (A.X (g⁻¹ * c)) := by
  have h1 : ∀ c, fm y' (A.X c) = fm y (A.X (g⁻¹ * c)) := by
    intro c
    have := fm_moveX (A := A) g⁻¹ c y
    rwa [inv_inv, h] at this
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · have h2 := hP' g
    rwa [h1, inv_mul_cancel, X_one, fm_e0] at h2
  · have h2 := h1 1
    rw [X_one, fm_e0, mul_one] at h2
    rw [h2]; exact hP _

theorem act_inv {y y' : V} (hP : InP A y) (hP' : InP A y') {g : G} (h : A.ρ g y = y') :
    fm y (A.X g⁻¹) = y.1 := by
  obtain ⟨h1, h2⟩ := ac_move hP hP' h
  have := h2 1
  rw [X_one, fm_e0, mul_one] at this
  rw [← this, h1]

theorem not_e0 {y : V} (hy : HH y) (hP : InP A y) {c : G} (hc : c ≠ 1) (ha : fm y (A.X c) = y.1)
    (g : G) : A.ρ g y ≠ e0 := by
  intro h
  have h1 : A.X g⁻¹ = y := by unfold Act.X; rw [← h, ρ_inv]
  have h2 := hP g⁻¹
  rw [h1, hy.2] at h2
  have h3 := HH_ge hy
  have h4 : y.1 = 1 := le_antisymm h2 h3
  have h5 := hy.2
  simp only [fm] at h5
  rw [h4] at h5
  have h6 : y.2.1 = 0 := by nlinarith [mul_self_nonneg y.2.1, mul_self_nonneg y.2.2]
  have h7 : y.2.2 = 0 := by nlinarith [mul_self_nonneg y.2.1, mul_self_nonneg y.2.2]
  have h8 := X_gt (A := A) hc
  simp only [fm, h4, h6, h7] at ha
  linarith

theorem E_E {y y' : V} {a b : G} (hP : InP A y) (hP' : InP A y') (h : Et A a y) (h' : Et A b y')
    {g : G} (hg : A.ρ g y = y') : b = a ∨ b = a⁻¹ := by
  obtain ⟨e1, e2⟩ := ac_move hP hP' hg
  have h1 := act_inv hP hP' hg
  have h2 := e2 b
  rw [h'.2.1, e1] at h2
  by_cases hg1 : g⁻¹ = 1
  · left
    rw [hg1, one_mul] at h2
    exact h.2.2 b h'.1 h2.symm
  · right
    have h3 := h.2.2 _ hg1 h1
    rw [h3] at h2
    by_cases h4 : a * b = 1
    · exact eq_inv_of_mul_eq_one_right h4
    · have := h.2.2 _ h4 h2.symm
      exact absurd (by simpa using this) h'.1

theorem E_V (L : Pol A) {y y' : V} {a : G} {k} (hP : InP A y) (h : Et A a y) (h' : Vx L k y')
    {g : G} (hg : A.ρ g y = y') : False := by
  obtain ⟨e1, e2⟩ := ac_move hP h'.2.1 hg
  have h1 := act_inv hP h'.2.1 hg
  have h2 := e2 (L.γ k)
  have h3 := e2 (L.γ (L.nx k))
  rw [h'.2.2.1, e1] at h2
  rw [h'.2.2.2.1, e1] at h3
  have hne : L.γ k ≠ L.γ (L.nx k) := by
    intro h
    have h1 := γinj L h
    have := crp L k
    rw [← h1] at this
    simp only [cr] at this; linarith
  have T : ∀ c, fm y (A.X c) = y.1 → c = 1 ∨ c = a := fun c hc => by
    by_cases hc1 : c = 1
    · exact Or.inl hc1
    · exact Or.inr (h.2.2 c hc1 hc)
  have n1 : g⁻¹ ≠ g⁻¹ * L.γ k := fun h => L.γ1 k (by simpa using h)
  have n2 : g⁻¹ ≠ g⁻¹ * L.γ (L.nx k) := fun h => L.γ1 (L.nx k) (by simpa using h)
  have n3 : g⁻¹ * L.γ k ≠ g⁻¹ * L.γ (L.nx k) := fun h => hne (mul_left_cancel h)
  rcases T _ h1 with a1 | a1 <;> rcases T _ h2.symm with a2 | a2 <;> rcases T _ h3.symm with a3 | a3
  · exact n1 (a1.trans a2.symm)
  · exact n1 (a1.trans a2.symm)
  · exact n2 (a1.trans a3.symm)
  · exact n3 (a2.trans a3.symm)
  · exact n3 (a2.trans a3.symm)
  · exact n2 (a1.trans a3.symm)
  · exact n1 (a1.trans a2.symm)
  · exact n1 (a1.trans a2.symm)

theorem V_V (L : Pol A) {y y' : V} {k l} (h : Vx L k y) (h' : Vx L l y') {g : G} (hg : A.ρ g y = y') :
    ∃ n, L.σ^[n] (L.nx k) = L.nx l := by
  obtain ⟨n, hn⟩ := reach L h (act_inv h.2.1 h'.2.1 hg)
  obtain ⟨i, hi, hv, _⟩ := orb L h n
  rw [hn, inv_inv, hg] at hv
  exact ⟨n, by rw [← hi, Vx_idx L hv h']⟩

theorem fm_JX (y : V) (h : G) : fm (Jj y) (A.X h) = fm y (A.X (A.w h)) := by
  rw [fm_J', w_X]
theorem InP_J {y : V} (h : InP A y) : InP A (Jj y) := fun g => by rw [fm_JX]; exact h _

theorem Vx_J (L : Pol A) {k} {v : V} (h : Vx L k v) : Vx L (L.an k) (Jj v) := by
  refine ⟨HH_J h.1, InP_J h.2.1, ?_, ?_, ?_⟩
  · rw [fm_JX, γan, w_w]; exact h.2.2.1
  · rw [fm_JX, nx_an, γan, w_w]; exact h.2.2.2.1
  · intro c hc hac
    rw [fm_JX] at hac
    have := h.2.2.2.2 _ (w_ne hc) hac
    rw [w_pt] at this
    rw [nx_an, P_an, P_an]
    simp only [cr, Complex.neg_re, Complex.neg_im] at *
    constructor <;> linarith [this.1, this.2]

theorem V_fx (L : Pol A) {k} {v : V} (h : Vx L k v) {n : ℕ} (hn : L.σ^[n] (L.nx k) = L.an (L.nx k)) :
    ∃ c, A.ρ c v = Jj v := by
  obtain ⟨i, hi, hv, _⟩ := orb L h n
  rw [hn, ← nx_an] at hi
  rw [nx_inj L hi] at hv
  exact ⟨_, Vx_unique L hv (Vx_J L h)⟩

theorem E_anti (L : Pol A) {y : V} {k} (hP : InP A y) (h : Et A (L.γ k) y) {c : G}
    (hc : A.ρ c y = Jj y) : L.sp k = L.an k := by
  obtain ⟨e1, e2⟩ := ac_move hP (InP_J hP) hc
  have h1 := act_inv hP (InP_J hP) hc
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [A.one] at hc
    have hh := h.2.1
    have h3 : fm y (A.X (A.w (L.γ k))) = y.1 := by rw [← fm_JX, ← hc]; exact hh
    have h4 := h.2.2 _ (w_ne h.1) h3
    have h5 := congrArg (pt A) h4
    rw [w_pt] at h5
    have h6 := L.sd k
    obtain ⟨_, z, hz, _⟩ := h6
    rw [L.Pγ] at h5
    have h7 : dt z (-L.P k) = - dt z (L.P k) := by simp [dt]; ring
    rw [h5] at h7
    linarith
  have h2 : c⁻¹ = L.γ k := h.2.2 _ (inv_ne_one.2 hc1) h1
  have h3 : fm y (A.X (A.w c)) = y.1 := by
    rw [← fm_JX, e2, inv_mul_cancel, X_one, fm_e0]
  have h4 := h.2.2 _ (w_ne hc1) h3
  apply γinj L
  rw [γsp, γan]
  conv_rhs => rw [← h4, w_w]
  rw [← h2, inv_inv]

theorem anti_E (L : Pol A) {k} (hk : L.sp k = L.an k) : ∃ y, Fx A y ∧ Et A (L.γ k) y := by
  obtain ⟨hg, η, h0, h1, h2⟩ := L.side k
  set g := L.γ k with hgdef
  have hwg : A.w g = g⁻¹ := by rw [hgdef, ← γan, ← hk, γsp]
  have hwgi : A.w g⁻¹ = g := by rw [w_inv, hwg, inv_inv]
  set τ := Jj (A.ρ g⁻¹ η) with hτ
  have ht1 : τ.1 = η.1 := by
    rw [hτ]; change (A.ρ g⁻¹ η).1 = _; rw [fst_move, h1]
  have htX : ∀ h, fm τ (A.X h) = fm η (A.X (g * A.w h)) := by
    intro h; rw [hτ, fm_JX, fm_moveX]
  have h3 : ∀ h, h ≠ 1 → h ≠ g → η.1 < fm τ (A.X h) := by
    intro h hh hhg
    rw [htX]
    apply h2
    · intro h4
      have h5 : A.w h = A.w g := by rw [hwg]; exact eq_inv_of_mul_eq_one_right h4
      exact hhg (by rw [← w_w (A := A) h, h5, w_w])
    · intro h4; exact w_ne (A := A) hh (by simpa using h4)
  have h4 : fm τ (A.X g) = η.1 := by rw [htX, hwg, mul_inv_cancel, X_one, fm_e0]
  have hy0 : 0 < (η + τ).1 := by change 0 < η.1 + τ.1; rw [ht1]; linarith
  have hy1 : (η + τ).1 = η.1 + η.1 := by change η.1 + τ.1 = _; rw [ht1]
  have hac : fm (η + τ) (A.X g) = (η + τ).1 := by rw [fm_add, h1, h4, hy1]
  have hst : ∀ h, h ≠ 1 → h ≠ g → (η + τ).1 < fm (η + τ) (A.X h) := by
    intro h hh hhg; rw [fm_add, hy1]; linarith [h2 h hh hhg, h3 h hh hhg]
  have hP : InP A (η + τ) := by
    intro h
    by_cases hh : h = 1
    · rw [hh, X_one, fm_e0]
    by_cases hhg : h = g
    · rw [hhg, hac]
    exact (hst h hh hhg).le
  have hn := L.norm _ ((L.K _ hy0).2 hP)
  have hfmp : 0 < fm (η + τ) (η + τ) := by
    simp only [zt] at hn
    have h5 := hy0.ne'
    rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)] at hn
    simp only [fm]; nlinarith
  obtain ⟨c, hc, hH⟩ := normalise hy0 hfmp
  have hfix : A.ρ g⁻¹ (η + τ) = Jj (η + τ) := by
    have e1 : A.ρ g⁻¹ η = Jj τ := by rw [hτ, Jj_Jj]
    have e2 : A.ρ g⁻¹ τ = Jj η := by
      have h5 : A.ρ (A.w g⁻¹) (Jj η) = τ := by rw [A.hw, Jj_Jj]
      rw [← h5, hwgi, ρ_inv]
    rw [map_add, e1, e2]
    simp only [Jj]
    ext <;> simp <;> ring
  have h1s : ∀ v : V, (c • v).1 = c * v.1 := fun v => rfl
  refine ⟨c • (η + τ), ⟨hH, ?_, g⁻¹, ?_⟩, hg, ?_, ?_⟩
  · intro h; rw [fm_smul, h1s]; exact mul_le_mul_of_nonneg_left (hP h) hc.le
  · rw [map_smul, hfix]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Jj] <;> ring
  · rw [fm_smul, hac]; rfl
  · intro h hh hac'
    by_contra hhg
    rw [fm_smul, h1s] at hac'
    exact (hst h hh hhg).ne' (mul_left_cancel₀ hc.ne' hac')

theorem cwmost (S : Finset ℂ) (z p0 : ℂ) (hz : Kp S z) (hp0 : p0 ∈ S) (h0 : dt z p0 = 1) :
    ∃ p, Sd S p ∧ dt z p = 1 ∧ ∀ r ∈ S, dt z r = 1 → 0 ≤ cr p r := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_min_image (S.filter fun r => dt z r = 1) (fun r => cr z r)
    ⟨p0, by simp [hp0, h0]⟩
  rw [Finset.mem_filter] at hp
  have hn := nz_of_act h0
  have hc : ∀ r ∈ S, dt z r = 1 → 0 ≤ cr p r := by
    intro r hr h1
    have h2 := hmax r (by simp [hr, h1])
    have h3 := act_id z p r hp.2 h1
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hn h]
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2, hc⟩
  refine perturb S z ⟨p.im, -p.re⟩ p hp.2 (by simp [dt]; ring) ?_
  intro q hq hqp
  rcases (hz q hq).lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    have h1 := hc q hq h
    have h2 : cr p q ≠ 0 := fun h3 => hqp (eq_of_cr hp.2 h h3).symm
    have h3 : 0 < cr p q := lt_of_le_of_ne h1 (Ne.symm h2)
    simp only [dt, cr] at *
    linarith

theorem types (L : Pol A) {y : V} (hy : Fx A y) (h0 : ∀ g, A.ρ g y ≠ e0) :
    (∃ k, Et A (L.γ k) y) ∨ ∃ k, Vx L k y := by
  obtain ⟨hH, hP, c, hc⟩ := hy
  have h1 := act_inv hP (InP_J hP) hc
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [A.one] at hc
    apply h0 1
    rw [A.one]
    have e1 : y.2.1 = -y.2.1 := congrArg (fun v : V => v.2.1) hc
    have e2 : y.2.2 = -y.2.2 := congrArg (fun v : V => v.2.2) hc
    have e3 : y.2.1 = 0 := by linarith
    have e4 : y.2.2 = 0 := by linarith
    have e5 := hH.2
    have e6 := HH_ge hH
    simp only [fm, e3, e4] at e5
    exact Prod.ext (by simp only [e0]; nlinarith) (Prod.ext e3 e4)
  have hci := inv_ne_one.2 hc1
  have hK := (L.K y hH.1).2 hP
  have hS := L.acS y hH.1 hP
  have hd := (key_eq hH.1 hci).2 h1
  obtain ⟨p, hps, hpa, hpm⟩ := cwmost L.S (zt y) _ hK (hS _ hci h1) hd
  obtain ⟨q, hqs, hqa, hqm⟩ := ccwmost L.S (zt y) _ hK (hS _ hci h1) hd
  obtain ⟨k, rfl⟩ := L.sds p hps
  by_cases hpq : L.P k = q
  · left
    refine ⟨k, L.γ1 k, by rw [← key_eq hH.1 (L.γ1 k), L.Pγ]; exact hpa, ?_⟩
    intro h hh hac
    have ha := (key_eq hH.1 hh).2 hac
    have e1 := hpm _ (hS h hh hac) ha
    have e2 := hqm _ (hS h hh hac) ha
    apply pt_inj hh (L.γ1 k) (A := A)
    rw [L.Pγ]
    apply eq_of_cr ha hpa
    rw [← hpq] at e2
    simp only [cr] at *; linarith
  · right
    have hfl : Fl L.S (L.P k) q (zt y) := by
      refine ⟨hps.1, hqs.1, hK, hpa, hqa, ?_, fun r hr hra => ⟨hpm r hr hra, hqm r hr hra⟩⟩
      exact lt_of_le_of_ne (hpm q hqs.1 hqa) fun h => hpq (eq_of_cr hpa hqa h.symm)
    obtain ⟨z', hz'⟩ := L.fl k
    have := Fl_unique L.S hfl hz' hqs (L.sd _)
    rw [this] at hfl
    exact ⟨k, ofFl L hH hfl⟩

theorem fixP (A : Act G) : ∃ y1, Fx A y1 ∧ (∀ g, A.ρ g y1 ≠ e0) ∧
    ∀ y, Fx A y → (∀ g, A.ρ g y ≠ e0) → ∃ g, A.ρ g y = y1 := by
  obtain ⟨y1, hH, ⟨h, hh⟩, hn, hall⟩ := A.fix
  obtain ⟨g, _, hg⟩ := Set.exists_min_image {g | fm y1 (A.X g) ≤ fm y1 (A.X 1)}
    (fun g => fm y1 (A.X g)) (finAt hH _) ⟨1, le_refl (fm y1 (A.X 1))⟩
  have hmin : ∀ g', fm y1 (A.X g) ≤ fm y1 (A.X g') := by
    intro g'
    by_cases h' : fm y1 (A.X g') ≤ fm y1 (A.X 1)
    · exact hg g' h'
    · push Not at h'
      exact (hg 1 (le_refl (fm y1 (A.X 1)))).trans h'.le
  refine ⟨A.ρ g⁻¹ y1, ⟨HH_ρ hH _, ?_, A.w g⁻¹ * h * g, ?_⟩, ?_, ?_⟩
  · intro c; rw [fst_move, fm_moveX]; exact hmin _
  · rw [A.mul, ρ_inv', A.mul, hh, A.hw, Jj_Jj]
  · intro c hc; rw [← A.mul] at hc; exact hn _ hc
  · intro y hy hy0
    rcases hall y hy.1 hy.2.2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact absurd hc (hy0 c)
    · exact ⟨g⁻¹ * c, by rw [A.mul, hc]⟩

theorem final (A : Act G) : ∃ (E : ℕ) (hE : 1 ≤ E) (sp : Equiv.Perm (Fin (2 * E))),
      let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (sp k)
      let rels : Set (FreeGroup (Fin (2 * E))) :=
        { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
              (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
                FreeGroup.of (σ^[i.1] k)).prod) }
      (∀ k, sp (sp k) = k) ∧ (∀ k, sp k ≠ k) ∧ (∀ k, sp (anti k) = anti (sp k)) ∧
      (((∃! e : Fin E, sp ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
          ∀ k n, σ^[n] k ≠ anti k) ∨
        ((∀ k, sp k ≠ anti k) ∧ ∃ k₀, (∃ n, σ^[n] k₀ = anti k₀) ∧
          ∀ k, (∃ n, σ^[n] k = anti k) → ∃ m, σ^[m] k₀ = k)) ∧
      Nonempty (G ≃* PresentedGroup rels) := by
  obtain ⟨L⟩ := exPol (A := A)
  refine ⟨L.E, L.hE, Function.Involutive.toPerm L.sp (sp_sp L), ?_⟩
  intro nxt anti σ rels
  have hσ : σ = L.σ := rfl
  have hanti : anti = L.an := rfl
  have hspc : ∀ k, (Function.Involutive.toPerm L.sp (sp_sp L)) k = L.sp k := fun k => rfl
  refine ⟨sp_sp L, ?_, sp_an L, ?_, presG L rels rfl⟩
  · intro k hk
    have h1 : L.γ k = (L.γ k)⁻¹ := by rw [← γsp]; exact congrArg L.γ hk.symm
    apply A.tf _ (L.γ1 k)
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by rw [pow_two]; nth_rewrite 2 [h1]; exact mul_inv_cancel _⟩
  · rw [hσ, hanti]
    simp only [hspc]
    obtain ⟨y1, hy1, hy10, hall⟩ := fixP A
    -- vertex cycles that contain their antipode
    have hV : ∀ k, (∃ n, L.σ^[n] k = L.an k) → ∃ l v g, L.nx l = k ∧ Vx L l v ∧ A.ρ g v = y1 := by
      rintro k ⟨n, hn⟩
      obtain ⟨l, rfl⟩ := nx_surj L k
      obtain ⟨v, hv⟩ := exVx L l
      obtain ⟨g, hg⟩ := hall v ⟨hv.1, hv.2.1, V_fx L hv hn⟩ (not_e0 hv.1 hv.2.1 (L.γ1 _) hv.2.2.1)
      exact ⟨l, v, g, rfl, hv, hg⟩
    have hEE : ∀ k, L.sp k = L.an k → ∃ y g, InP A y ∧ Et A (L.γ k) y ∧ A.ρ g y = y1 := by
      intro k hk
      obtain ⟨y, hy, he⟩ := anti_E L hk
      obtain ⟨g, hg⟩ := hall y hy (not_e0 hy.1 hy.2.1 he.1 he.2.1)
      exact ⟨y, g, hy.2.1, he, hg⟩
    have hinv : ∀ {v w : V} {g : G}, A.ρ g v = w → A.ρ g⁻¹ w = v := by
      rintro v w g rfl; exact ρ_inv g v
    rcases types L hy1 hy10 with ⟨k1, hk1⟩ | ⟨k1, hk1⟩
    · left
      have ha1 : L.sp k1 = L.an k1 := by
        obtain ⟨c, hc⟩ := hy1.2.2
        exact E_anti L hy1.2.1 hk1 hc
      have huniq : ∀ k, L.sp k = L.an k → k = k1 ∨ k = L.an k1 := by
        intro k hk
        obtain ⟨y, g, hP, he, hg⟩ := hEE k hk
        rcases E_E hy1.2.1 hP hk1 he (hinv hg) with h | h
        · exact Or.inl (γinj L h)
        · right; apply γinj L; rw [h, ← γsp, ha1]
      have ha2 : L.sp (L.an k1) = L.an (L.an k1) := by rw [sp_an, ha1]
      have hE := L.hE
      have hk1l := k1.2
      constructor
      · by_cases hlt : k1.1 < L.E
        · refine ⟨⟨k1.1, hlt⟩, ha1, ?_⟩
          intro e he
          have hel := e.2
          rcases huniq _ he with h | h
          · exact Fin.ext (congrArg (fun x : Fin (2 * L.E) => x.1) h)
          · exfalso
            have h2 : e.1 = (k1.1 + L.E) % (2 * L.E) := congrArg (fun x : Fin (2 * L.E) => x.1) h
            rw [Nat.mod_eq_of_lt (by omega)] at h2
            omega
        · have hv : (L.an k1).1 = k1.1 - L.E := by
            change (k1.1 + L.E) % (2 * L.E) = _
            rw [show k1.1 + L.E = (k1.1 - L.E) + 2 * L.E by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hf : (⟨k1.1 - L.E, by omega⟩ : Fin (2 * L.E)) = L.an k1 := Fin.ext hv.symm
          refine ⟨⟨k1.1 - L.E, by omega⟩, ?_, ?_⟩
          · change L.sp ⟨k1.1 - L.E, by omega⟩ = L.an ⟨k1.1 - L.E, by omega⟩
            rw [hf]; exact ha2
          intro e he
          have hel := e.2
          rcases huniq _ he with h | h
          · exfalso
            have h2 : e.1 = k1.1 := congrArg (fun x : Fin (2 * L.E) => x.1) h
            omega
          · apply Fin.ext
            have h2 : e.1 = (L.an k1).1 := congrArg (fun x : Fin (2 * L.E) => x.1) h
            rw [h2, hv]
      · intro k n hn
        obtain ⟨l, v, g, _, hv, hg⟩ := hV k ⟨n, hn⟩
        exact E_V L hy1.2.1 hk1 hv (hinv hg)
    · right
      constructor
      · intro k hk
        obtain ⟨y, g, hP, he, hg⟩ := hEE k hk
        exact E_V L hP he hk1 hg
      · refine ⟨L.nx k1, ?_, ?_⟩
        · obtain ⟨c, hc⟩ := hy1.2.2
          obtain ⟨n, hn⟩ := V_V L hk1 (Vx_J L hk1) hc
          exact ⟨n, by rw [hn, nx_an]⟩
        · intro k hk
          obtain ⟨l, v, g, rfl, hv, hg⟩ := hV k hk
          exact V_V L hk1 hv (hinv hg)

end geo
end OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H2

open OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H2 in
theorem mo442186_sol_h222 : OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.H2 := by
  intro Γ _ h1 h2 h3 h4 h5 h6
  obtain ⟨A⟩ := mkAct Γ h1 h2 h3 h4 h5 h6
  exact final A
end OMAWrapH222

theorem OMA.solution : type_of% @OMA.S_mo_442186_c2.main :=
  OMA.R_mo_442186_c2_R1.main mo442186_sol_h1
    (OMA.R_mo_442186_c2_R1_H2_R1.main mo442186_sol_h21
      (OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.main mo442186_sol_h221 mo442186_sol_h222))
