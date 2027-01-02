import OMAStatements.S_mo_434028_c3
import Mathlib

/-!
Proof of `OMA.S_mo_434028_c3.main`.
The basic digit-algorithm lemmas (`spec`, `mem_units`, `step_b`, `b_not`, `b_ne`, `zero_not`,
`unit_of`, `uniq`, `exists_reach`, and `reaches_b_iff`) are reused from `mo-434028-c2`.
-/

open OMA.S_mo_434028_c3

namespace OMA.P_mo_434028_c3

/-! Section 1: Foundation from `mo-434028-c2` and `step` arithmetic -/

lemma spec (z : GaussianInt) : z = b * step z + (digit z : GaussianInt) := by
  apply Zsqrtd.ext <;> simp [b, step, digit] <;> omega

lemma mem_units (z : GaussianInt) :
    z ∈ units ↔ (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨ (z.re = 0 ∧ z.im = 1) ∨
      (z.re = 0 ∧ z.im = -1) := by
  simp only [units, Set.mem_insert_iff, Set.mem_singleton_iff, Zsqrtd.ext_iff]
  simp

lemma step_b (z : GaussianInt) : step (b * z) = z := by
  apply Zsqrtd.ext <;> simp [b, step, digit] <;> omega

lemma step_b_add_one (z : GaussianInt) : step (b * z + 1) = z := by
  apply Zsqrtd.ext <;> simp [b, step, digit] <;> omega

lemma step_zero : step 0 = 0 := by decide

lemma stepN_zero (m : ℕ) : step^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, step_zero, ih]

lemma digit_zero_or_one (z : GaussianInt) : digit z = 0 ∨ digit z = 1 := by
  simp only [digit]
  exact Int.emod_two_eq_zero_or_one (z.re + z.im)

lemma step_add (z c : GaussianInt) :
    step (z + c) = step z + step (c + (digit z : GaussianInt)) := by
  apply Zsqrtd.ext <;> simp [step, digit] <;> omega

lemma step_add_mul_b (z w : GaussianInt) : step (z + w * b) = step z + w := by
  apply Zsqrtd.ext <;> simp [b, step, digit] <;> omega

lemma stepN_add_mul_b_pow (m : ℕ) (z w : GaussianInt) :
    step^[m] (z + w * b ^ m) = step^[m] z + w := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hpow : w * b ^ (m + 1) = (w * b ^ m) * b := by ring
    rw [hpow, step_add_mul_b]
    exact ih (step z)

lemma stepN_mul_b_pow (m : ℕ) (w : GaussianInt) : step^[m] (w * b ^ m) = w := by
  have h := stepN_add_mul_b_pow m 0 w
  simpa [stepN_zero] using h

lemma stepN_neg_b_pow (m : ℕ) : step^[m] (-(b ^ m)) = -1 := by
  have h := stepN_mul_b_pow m (-1)
  simpa using h

lemma stepN_neg_b : step^[1] (-b) = -1 := by
  have h := stepN_neg_b_pow 1
  rwa [pow_one] at h

lemma stepN_b_mul (m : ℕ) (z : GaussianInt) : step^[m + 1] (b * z) = step^[m] z := by
  rw [Function.iterate_succ_apply, step_b]

lemma b_not (z : GaussianInt) : b * z ∉ units := by
  rw [mem_units]; simp [b]; omega

lemma b_ne (z : GaussianInt) (h : z ≠ 0) : b * z ≠ 0 := by
  intro h'
  apply h
  have := step_b z
  rw [h'] at this
  rw [← this]; decide

lemma zero_not (u : GaussianInt) : ¬ Reaches 0 u := by
  intro h; cases h with
  | stop _ hu => rw [mem_units] at hu; simp at hu
  | next _ _ _ hz _ => exact hz rfl

lemma unit_of (z u : GaussianInt) (h : Reaches z u) : u ∈ units := by
  induction h with
  | stop u hu => exact hu
  | next z u _ _ _ ih => exact ih

lemma uniq (z u v : GaussianInt) (h : Reaches z u) (h' : Reaches z v) : u = v := by
  induction h generalizing v with
  | stop u hu =>
    cases h' with
    | stop _ _ => rfl
    | next _ _ hn _ _ => exact absurd hu hn
  | next z u hn hz _ ih =>
    cases h' with
    | stop _ hv => exact absurd hv hn
    | next _ _ _ _ h2 => exact ih v h2

lemma not_reaches_of_reaches {z u v : GaussianInt} (hu : Reaches z u) (hne : u ≠ v) :
    ¬ Reaches z v :=
  fun hv => hne (uniq z u v hu hv)

lemma exists_reach : ∀ n : ℕ, ∀ z : GaussianInt, (z.re ^ 2 + z.im ^ 2).toNat = n → z ≠ 0 →
    ∃ u, Reaches z u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hn hz
  by_cases hu : z ∈ units
  · exact ⟨z, Reaches.stop z hu⟩
  have hz' : ¬ (z.re = 0 ∧ z.im = 0) := fun h => hz (Zsqrtd.ext h.1 h.2)
  have hsz : step z ≠ 0 := by
    intro h0
    have := spec z
    rw [h0, mul_zero, zero_add] at this
    have h1 := congrArg Zsqrtd.re this
    have h2 := congrArg Zsqrtd.im this
    simp [digit] at h1 h2
    rw [mem_units] at hu
    omega
  obtain ⟨x, y⟩ := z
  simp only at hz' hn
  rw [mem_units] at hu
  simp only at hu
  by_cases hex : (x = -2 ∧ y = 1) ∨ (x = -2 ∧ y = -1)
  · rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨-⟨0, 1⟩, Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_⟩
      have e1 : step ⟨-2, 1⟩ = ⟨2, 1⟩ := by decide
      rw [e1]
      refine Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_
      have e2 : step ⟨2, 1⟩ = -⟨0, 1⟩ := by decide
      rw [e2]
      exact Reaches.stop _ (by rw [mem_units]; decide)
    · refine ⟨-1, Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_⟩
      have e1 : step ⟨-2, -1⟩ = ⟨1, 2⟩ := by decide
      rw [e1]
      refine Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_
      have e2 : step ⟨1, 2⟩ = ⟨1, -1⟩ := by decide
      rw [e2]
      refine Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_
      have e3 : step ⟨1, -1⟩ = -1 := by decide
      rw [e3]
      exact Reaches.stop _ (by rw [mem_units]; decide)
  have hlt : ((step ⟨x, y⟩).re ^ 2 + (step ⟨x, y⟩).im ^ 2) < x ^ 2 + y ^ 2 := by
    obtain ⟨p, hp⟩ : ∃ p, (step ⟨x, y⟩).re = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, (step ⟨x, y⟩).im = q := ⟨_, rfl⟩
    rw [hp, hq]
    simp only [step, digit] at hp hq
    rcases Int.emod_two_eq_zero_or_one (x + y) with ht | ht <;> rw [ht] at hp hq
    · have e1 : 2 * p = -x + y := by omega
      have e2 : 2 * q = -x - y := by omega
      have : 0 < x ^ 2 + y ^ 2 := by
        by_contra hc; apply hz'; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      have h4 : 4 * (p ^ 2 + q ^ 2) = (-x + y) ^ 2 + (-x - y) ^ 2 := by rw [← e1, ← e2]; ring
      nlinarith
    · have e1 : 2 * p = -(x - 1) + y := by omega
      have e2 : 2 * q = -(x - 1) - y := by omega
      have key : 3 ≤ (x + 1) ^ 2 + y ^ 2 := by
        by_cases hb : 2 ≤ |x + 1| ∨ 2 ≤ |y|
        · rcases hb with hb | hb
          · have := sq_abs (x + 1); nlinarith [sq_nonneg y]
          · have := sq_abs y; nlinarith [sq_nonneg (x + 1)]
        · push Not at hb
          rw [abs_lt, abs_lt] at *
          have h1 : -3 < x := by omega
          have h2 : x < 1 := by omega
          have h3 : -2 < y := by omega
          have h4 : y < 2 := by omega
          interval_cases x <;> interval_cases y <;> simp_all <;> omega
      have h4 : 4 * (p ^ 2 + q ^ 2) = (-(x - 1) + y) ^ 2 + (-(x - 1) - y) ^ 2 := by
        rw [← e1, ← e2]; ring
      nlinarith
  have hnn : 0 ≤ (step ⟨x, y⟩).re ^ 2 + (step ⟨x, y⟩).im ^ 2 := by positivity
  obtain ⟨u, hr⟩ := ih _ (by rw [← hn]; omega) (step ⟨x, y⟩) rfl hsz
  exact ⟨u, Reaches.next _ _ (by rw [mem_units]; simpa using hu) hz hr⟩

lemma reaches_b_iff (z u : GaussianInt) : Reaches (b * z) u ↔ Reaches z u := by
  constructor
  · intro h
    cases h with
    | stop _ hu => exact absurd hu (b_not z)
    | next _ _ _ _ h2 => rwa [step_b] at h2
  · intro h
    by_cases hz : z = 0
    · subst hz; exact absurd h (zero_not u)
    · exact Reaches.next _ _ (b_not z) (b_ne z hz) (by rwa [step_b])

/-! Section 2: Computable evaluator and block characterization of `Reaches` -/

def evalReaches : ℕ → GaussianInt → Option GaussianInt
  | 0, _ => none
  | k + 1, z =>
    if z = 1 ∨ z = -1 ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ then some z
    else if z = 0 then none
    else evalReaches k (step z)

lemma reaches_of_eval : ∀ (k : ℕ) (z u : GaussianInt), evalReaches k z = some u → Reaches z u
  | 0, _, _, h => by simp [evalReaches] at h
  | k + 1, z, u, h => by
    simp only [evalReaches] at h
    by_cases hu : z = 1 ∨ z = -1 ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩
    · simp only [hu, ↓reduceIte, Option.some.injEq] at h
      subst h
      apply Reaches.stop
      rcases hu with rfl | rfl | rfl | rfl <;> rw [mem_units] <;> simp
    · simp only [hu, ↓reduceIte] at h
      by_cases hz : z = 0
      · simp [hz] at h
      · simp only [hz, ↓reduceIte] at h
        have hnot : z ∉ units := by
          rw [mem_units]
          intro hmem
          apply hu
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact Zsqrtd.ext h1 h2
          · right; left; exact Zsqrtd.ext h1 h2
          · right; right; left; exact Zsqrtd.ext h1 h2
          · right; right; right; exact Zsqrtd.ext h1 h2
        exact Reaches.next z u hnot hz (reaches_of_eval k (step z) u h)

def notReachesBool (k : ℕ) (z u : GaussianInt) : Bool :=
  if z = 0 then true
  else match evalReaches k z with
  | some v => v != u
  | none => false

lemma not_reaches_of_bool {k : ℕ} {z u : GaussianInt} (h : notReachesBool k z u = true) :
    ¬ Reaches z u := by
  unfold notReachesBool at h
  split_ifs at h with hz
  · subst hz; exact zero_not u
  · cases he : evalReaches k z with
    | none => simp [he] at h
    | some v =>
      simp only [he, bne_iff_ne, ne_eq] at h
      exact not_reaches_of_reaches (reaches_of_eval k z v he) h

/-- The forward `step`-orbit of `units` after at least one step. -/
def Forbidden : Set GaussianInt := {0, 1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩}

lemma step_mem_forbidden {x : GaussianInt} (hx : x ∈ Forbidden) : step x ∈ Forbidden := by
  simp only [Forbidden, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

lemma stepN_mem_forbidden (m : ℕ) {x : GaussianInt} (hx : x ∈ Forbidden) :
    step^[m] x ∈ Forbidden := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_mem_forbidden hx)

lemma step_unit_mem_forbidden {u : GaussianInt} (hu : u ∈ units) : step u ∈ Forbidden := by
  simp only [units, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  simp only [Forbidden, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma reaches_iff_of_stepN {z v u : GaussianInt} (hv : v ∉ Forbidden) :
    ∀ {m : ℕ}, step^[m] z = v → (Reaches z u ↔ Reaches v u)
  | 0, hm => by simp at hm; rw [hm]
  | m + 1, hm => by
    rw [Function.iterate_succ_apply] at hm
    have ih := reaches_iff_of_stepN (z := step z) (u := u) hv hm
    have hnot : z ∉ units := by
      intro hu
      exact hv (hm ▸ stepN_mem_forbidden m (step_unit_mem_forbidden hu))
    have hne : z ≠ 0 := by
      intro hz
      subst hz
      have h0 : (0 : GaussianInt) ∈ Forbidden := by simp [Forbidden]
      exact hv (hm ▸ stepN_mem_forbidden m (step_mem_forbidden h0))
    constructor
    · intro h
      cases h with
      | stop _ hu => exact absurd hu hnot
      | next _ _ _ _ hs => exact ih.mp hs
    · intro h
      exact Reaches.next z u hnot hne (ih.mpr h)

lemma stepN_root_unique {z v₁ v₂ : GaussianInt}
    (hv₁ : v₁ ∉ Forbidden) (hsv₁ : step v₁ ∈ Forbidden)
    (hv₂ : v₂ ∉ Forbidden) (hsv₂ : step v₂ ∈ Forbidden)
    {m n : ℕ} (hm : step^[m] z = v₁) (hn : step^[n] z = v₂) :
    m = n ∧ v₁ = v₂ := by
  have hmn : m = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : n = (n - m - 1) + 1 + m := by omega
      rw [heq, Function.iterate_add_apply, hm, Function.iterate_succ_apply] at hn
      exact hv₂ (hn ▸ stepN_mem_forbidden (n - m - 1) hsv₁)
    · have heq : m = (m - n - 1) + 1 + n := by omega
      rw [heq, Function.iterate_add_apply, hn, Function.iterate_succ_apply] at hm
      exact hv₁ (hm ▸ stepN_mem_forbidden (m - n - 1) hsv₂)
  subst hmn
  exact ⟨rfl, hm.symm.trans hn⟩

lemma preimage_step (z v : GaussianInt) (h : step z = v) : z = b * v ∨ z = b * v + 1 := by
  have hs := spec z
  rw [h] at hs
  rcases digit_zero_or_one z with h0 | h1
  · left; rw [h0] at hs; simpa using hs
  · right; rw [h1] at hs; simpa using hs

lemma not_mem_forbidden_roots :
    (⟨-1, 1⟩ : GaussianInt) ∉ Forbidden ∧
    (⟨-1, -1⟩ : GaussianInt) ∉ Forbidden ∧
    (⟨2, 1⟩ : GaussianInt) ∉ Forbidden ∧
    (⟨-2, 0⟩ : GaussianInt) ∉ Forbidden ∧
    (-1 : GaussianInt) ∉ Forbidden := by
  simp only [Forbidden, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

lemma step_roots_mem_forbidden :
    step (⟨-1, 1⟩ : GaussianInt) ∈ Forbidden ∧
    step (⟨-1, -1⟩ : GaussianInt) ∈ Forbidden ∧
    step (⟨2, 1⟩ : GaussianInt) ∈ Forbidden ∧
    step (⟨-2, 0⟩ : GaussianInt) ∈ Forbidden ∧
    step (-1 : GaussianInt) ∈ Forbidden := by
  simp only [Forbidden, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

lemma reaches_one_iff (z : GaussianInt) :
    Reaches z 1 ↔ z = 1 ∨ ∃ m : ℕ, step^[m] z = ⟨-1, 1⟩ := by
  constructor
  · intro h
    generalize hu : (1 : GaussianInt) = u at h
    induction h with
    | stop u hu' => subst hu; left; rfl
    | next z u hn hz _ ih =>
      subst hu
      rcases ih rfl with h1 | ⟨m, hm⟩
      · rcases preimage_step z 1 h1 with rfl | rfl
        · right; exact ⟨0, by decide⟩
        · exfalso; apply hn; rw [mem_units]; decide
      · right; exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  · rintro (rfl | ⟨m, hm⟩)
    · exact reaches_of_eval 10 1 1 (by decide)
    · exact (reaches_iff_of_stepN not_mem_forbidden_roots.1 hm).mpr
        (reaches_of_eval 10 ⟨-1, 1⟩ 1 (by decide))

lemma reaches_i_iff (z : GaussianInt) :
    Reaches z ⟨0, 1⟩ ↔ z = ⟨0, 1⟩ ∨ ∃ m : ℕ, step^[m] z = ⟨-1, -1⟩ := by
  constructor
  · intro h
    generalize hu : (⟨0, 1⟩ : GaussianInt) = u at h
    induction h with
    | stop u hu' => subst hu; left; rfl
    | next z u hn hz _ ih =>
      subst hu
      rcases ih rfl with h1 | ⟨m, hm⟩
      · rcases preimage_step z ⟨0, 1⟩ h1 with rfl | rfl
        · right; exact ⟨0, by decide⟩
        · exfalso; apply hn; rw [mem_units]; decide
      · right; exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  · rintro (rfl | ⟨m, hm⟩)
    · exact reaches_of_eval 10 ⟨0, 1⟩ ⟨0, 1⟩ (by decide)
    · exact (reaches_iff_of_stepN not_mem_forbidden_roots.2.1 hm).mpr
        (reaches_of_eval 10 ⟨-1, -1⟩ ⟨0, 1⟩ (by decide))

lemma reaches_neg_i_iff (z : GaussianInt) :
    Reaches z ⟨0, -1⟩ ↔
      z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩ ∨
      (∃ m : ℕ, step^[m] z = ⟨2, 1⟩) ∨
      (∃ m : ℕ, step^[m] z = ⟨-2, 0⟩) := by
  constructor
  · intro h
    generalize hu : (⟨0, -1⟩ : GaussianInt) = u at h
    induction h with
    | stop u hu' => subst hu; left; rfl
    | next z u hn hz _ ih =>
      subst hu
      rcases ih rfl with h1 | h2 | ⟨m, hm⟩ | ⟨m, hm⟩
      · rcases preimage_step z ⟨0, -1⟩ h1 with rfl | rfl
        · right; left; decide
        · right; right; left; exact ⟨0, by decide⟩
      · rcases preimage_step z ⟨1, 1⟩ h2 with rfl | rfl
        · right; right; right; exact ⟨0, by decide⟩
        · exfalso; apply hn; rw [mem_units]; decide
      · right; right; left; exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
      · right; right; right; exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  · rintro (rfl | rfl | ⟨m, hm⟩ | ⟨m, hm⟩)
    · exact reaches_of_eval 10 ⟨0, -1⟩ ⟨0, -1⟩ (by decide)
    · exact reaches_of_eval 10 ⟨1, 1⟩ ⟨0, -1⟩ (by decide)
    · exact (reaches_iff_of_stepN not_mem_forbidden_roots.2.2.1 hm).mpr
        (reaches_of_eval 10 ⟨2, 1⟩ ⟨0, -1⟩ (by decide))
    · exact (reaches_iff_of_stepN not_mem_forbidden_roots.2.2.2.1 hm).mpr
        (reaches_of_eval 10 ⟨-2, 0⟩ ⟨0, -1⟩ (by decide))

lemma reaches_neg_one_iff (z : GaussianInt) :
    Reaches z (-1) ↔ ∃ m : ℕ, step^[m] z = -1 := by
  constructor
  · intro h
    generalize hu : (-1 : GaussianInt) = u at h
    induction h with
    | stop u hu' => subst hu; exact ⟨0, rfl⟩
    | next z u hn hz _ ih =>
      rcases ih hu with ⟨m, hm⟩
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  · rintro ⟨m, hm⟩
    exact (reaches_iff_of_stepN not_mem_forbidden_roots.2.2.2.2 hm).mpr
      (reaches_of_eval 10 (-1) (-1) (by decide))

/-! Section 3: Adjacency and the 9-state carry automaton -/

def S7 : Set GaussianInt := {0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}
def S9 : Set GaussianInt := S7 ∪ {⟨1, -1⟩, ⟨-1, 1⟩}

lemma adj4_sub_mem_units {z w : GaussianInt} (h : Adj4 z w) : w - z ∈ units := by
  rw [mem_units]
  unfold Adj4 at h
  have h1 : (w.re - z.re) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w.im - z.im)]
  have h2 : (w.im - z.im) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w.re - z.re)]
  have hr1 : -1 ≤ w.re - z.re := by nlinarith
  have hr2 : w.re - z.re ≤ 1 := by nlinarith
  have hi1 : -1 ≤ w.im - z.im := by nlinarith
  have hi2 : w.im - z.im ≤ 1 := by nlinarith
  simp
  set dx := w.re - z.re
  set dy := w.im - z.im
  interval_cases dx <;> interval_cases dy <;> omega

lemma adj4_of_sub_mem_units {z w : GaussianInt} (h : w - z ∈ units) : Adj4 z w := by
  rw [mem_units] at h
  simp at h
  unfold Adj4
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

lemma adj4_imp_adj8 {z w : GaussianInt} (h : Adj4 z w) : Adj8 z w := by
  have hu := adj4_sub_mem_units h
  rw [mem_units] at hu
  simp at hu
  refine ⟨?_, ?_, ?_⟩
  · intro heq; subst heq; omega
  · rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num
  · rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num

lemma adj4_symm {z w : GaussianInt} (h : Adj4 z w) : Adj4 w z := by
  unfold Adj4 at h ⊢
  nlinarith

lemma adj8_symm {z w : GaussianInt} (h : Adj8 z w) : Adj8 w z := by
  rcases h with ⟨hne, hre, him⟩
  refine ⟨hne.symm, ?_, ?_⟩
  · rw [← abs_neg, neg_sub]; exact hre
  · rw [← abs_neg, neg_sub]; exact him

lemma sameComp_symm {Adj : GaussianInt → GaussianInt → Prop}
    (hsym : ∀ a b, Adj a b → Adj b a) {u z w : GaussianInt}
    (h : SameComp Adj u z w) : SameComp Adj u w z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hsym _ _ hstep.2.2⟩ ih

lemma sameComp_adj4_imp_adj8 {u z w : GaussianInt}
    (h : SameComp Adj4 u z w) : SameComp Adj8 u z w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hx ih => exact Relation.ReflTransGen.tail ih ⟨hx.1, hx.2.1, adj4_imp_adj8 hx.2.2⟩

lemma adj8_sub_mem_S9 {z w : GaussianInt} (h : Adj8 z w) : w - z ∈ S9 := by
  rcases h with ⟨_, hre, him⟩
  rw [abs_le] at hre him
  obtain ⟨h1, h2⟩ := hre
  obtain ⟨h3, h4⟩ := him
  have heq : w - z = ⟨w.re - z.re, w.im - z.im⟩ := by
    apply Zsqrtd.ext <;> simp
  rw [heq]
  set dx := w.re - z.re
  set dy := w.im - z.im
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  interval_cases dx <;> interval_cases dy <;> decide

lemma step_carry_S9 {c : GaussianInt} (hc : c ∈ S9) {t : ℤ} (ht : t = 0 ∨ t = 1) :
    step (c + (t : GaussianInt)) ∈ S7 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
  rcases ht with rfl | rfl <;>
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide

lemma stepN_sub_mem_S9_of_mem {z w : GaussianInt} (h : w - z ∈ S9) (m : ℕ) :
    step^[m] w - step^[m] z ∈ S9 := by
  induction m generalizing z w with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    have hw : w = z + (w - z) := by ring
    have hst : step w - step z = step ((w - z) + (digit z : GaussianInt)) := by
      conv_lhs => rw [hw, step_add]
      ring
    rw [hst]
    exact Or.inl (step_carry_S9 h (digit_zero_or_one z))

lemma stepN_sub_mem_S9 {z w : GaussianInt} (h : Adj8 z w) (m : ℕ) :
    step^[m] w - step^[m] z ∈ S9 :=
  stepN_sub_mem_S9_of_mem (adj8_sub_mem_S9 h) m

/-! Section 4: Finiteness of blocks and Feature 2 for colours `1`, `i`, `-i` -/

def Block (v : GaussianInt) (m : ℕ) : Set GaussianInt := {z | step^[m] z = v}

lemma block_finite (v : GaussianInt) (m : ℕ) : (Block v m).Finite := by
  induction m with
  | zero =>
    have : Block v 0 = {v} := by ext z; simp [Block]
    rw [this]; exact Set.finite_singleton v
  | succ m ih =>
    have hsub : Block v (m + 1) ⊆
        (fun w => b * w) '' Block v m ∪ (fun w => b * w + 1) '' Block v m := by
      intro z hz
      simp only [Block, Set.mem_ofPred_eq, Function.iterate_succ_apply] at hz
      rcases preimage_step z (step z) rfl with h0 | h1
      · left; exact ⟨step z, hz, h0.symm⟩
      · right; exact ⟨step z, hz, h1.symm⟩
    exact ((ih.image _).union (ih.image _)).subset hsub

lemma check_root_1_zero {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (1 + c) 1) : c = 0 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_10 {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨-1, 1⟩ + c) 1) : c = 0 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_i {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨0, 1⟩ + c) ⟨0, 1⟩) :
    c = 0 ∨ c = ⟨-1, 1⟩ := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · left; rfl
  case inr.inr => right; rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_110 {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨-1, -1⟩ + c) ⟨0, 1⟩) :
    c = 0 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_neg_i {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨0, -1⟩ + c) ⟨0, -1⟩) :
    c = 0 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_1110 {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨1, 1⟩ + c) ⟨0, -1⟩) :
    c = 0 ∨ c = 1 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · left; rfl
  · right; rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_1111 {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨2, 1⟩ + c) ⟨0, -1⟩) :
    c = 0 ∨ c = -1 := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · left; rfl
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · right; rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma check_root_11100 {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (⟨-2, 0⟩ + c) ⟨0, -1⟩) :
    c = 0 ∨ c = ⟨0, 1⟩ ∨ c = ⟨-1, 1⟩ := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · left; rfl
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · right; left; rfl
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · right; right; rfl

lemma check_root_neg_one {c : GaussianInt} (hc : c ∈ S9) (hr : Reaches (-1 + c) (-1)) :
    c = 0 ∨ c = ⟨-1, -1⟩ := by
  simp only [S9, S7, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · left; rfl
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · exact absurd hr (not_reaches_of_bool (k := 10) (by decide))
  · right; rfl
  all_goals exact absurd hr (not_reaches_of_bool (k := 10) (by decide))

lemma reaches_stepN_of_le {z v u : GaussianInt} (hv : v ∉ Forbidden)
    {m k : ℕ} (hk : k ≤ m) (hm : step^[m] z = v) (hu : Reaches v u) :
    Reaches (step^[k] z) u := by
  have heq : m = (m - k) + k := by omega
  rw [heq, Function.iterate_add_apply] at hm
  exact (reaches_iff_of_stepN hv hm).mpr hu

/-! Colour `1` finiteness -/

lemma adj8_color1_same {x y : GaussianInt}
    (hx : Reaches x 1) (hy : Reaches y 1) (hadj : Adj8 x y) :
    (x = 1 → y = 1) ∧ (∀ m : ℕ, step^[m] x = ⟨-1, 1⟩ → step^[m] y = ⟨-1, 1⟩) := by
  have h1 : ∀ a b, Reaches b 1 → Adj8 a b → a = 1 → b = 1 := by
    intro a b hb hab ha
    subst ha
    have hc : b - 1 ∈ S9 := adj8_sub_mem_S9 hab
    have hsum : b = 1 + (b - 1) := by ring
    have hc0 := check_root_1_zero hc (hsum ▸ hb)
    rw [hsum, hc0, add_zero]
  refine ⟨h1 x y hy hadj, fun m hm => ?_⟩
  rcases (reaches_one_iff y).mp hy with rfl | ⟨n, hn⟩
  · exfalso
    have hx1 := h1 1 x hx (adj8_symm hadj) rfl
    subst hx1
    exact not_mem_forbidden_roots.1 (hm ▸ stepN_mem_forbidden m (by simp [Forbidden]))
  · by_cases hle : m ≤ n
    · have hsy : Reaches (step^[m] y) 1 :=
        reaches_stepN_of_le not_mem_forbidden_roots.1 hle hn
          (reaches_of_eval 10 ⟨-1, 1⟩ 1 (by decide))
      have hc : step^[m] y - ⟨-1, 1⟩ ∈ S9 := by rw [← hm]; exact stepN_sub_mem_S9 hadj m
      have hsum : step^[m] y = ⟨-1, 1⟩ + (step^[m] y - ⟨-1, 1⟩) := by ring
      have hc0 := check_root_10 hc (hsum ▸ hsy)
      rw [hsum, hc0, add_zero]
    · have hlt : n ≤ m := by omega
      have hsx : Reaches (step^[n] x) 1 :=
        reaches_stepN_of_le not_mem_forbidden_roots.1 hlt hm
          (reaches_of_eval 10 ⟨-1, 1⟩ 1 (by decide))
      have hc : step^[n] x - ⟨-1, 1⟩ ∈ S9 := by
        rw [← hn]; exact stepN_sub_mem_S9 (adj8_symm hadj) n
      have hsum : step^[n] x = ⟨-1, 1⟩ + (step^[n] x - ⟨-1, 1⟩) := by ring
      have hc0 := check_root_10 hc (hsum ▸ hsx)
      have hnx : step^[n] x = ⟨-1, 1⟩ := by rw [hsum, hc0, add_zero]
      have hmn := (stepN_root_unique not_mem_forbidden_roots.1 step_roots_mem_forbidden.1
        not_mem_forbidden_roots.1 step_roots_mem_forbidden.1 hm hnx).1
      rwa [hmn]

lemma finite_comp8_color1 (z : GaussianInt) (hz : Reaches z 1) :
    (CompOf Adj8 1 z).Finite := by
  rcases (reaches_one_iff z).mp hz with rfl | ⟨m, hm⟩
  · have hsub : CompOf Adj8 1 1 ⊆ {1} := by
      intro w hw
      have : ∀ {a b}, SameComp Adj8 1 a b → a = 1 → b = 1 := by
        intro a b hab
        induction hab with
        | refl => intro h; exact h
        | tail _ hstep ih =>
          intro h1; exact (adj8_color1_same hstep.1 hstep.2.1 hstep.2.2).1 (ih h1)
      exact Set.mem_singleton_iff.mpr (this hw rfl)
    exact (Set.finite_singleton 1).subset hsub
  · have hsub : CompOf Adj8 1 z ⊆ Block ⟨-1, 1⟩ m := by
      intro w hw
      have : ∀ {a b}, SameComp Adj8 1 a b → step^[m] a = ⟨-1, 1⟩ → step^[m] b = ⟨-1, 1⟩ := by
        intro a b hab
        induction hab with
        | refl => intro h; exact h
        | tail _ hstep ih =>
          intro hma; exact (adj8_color1_same hstep.1 hstep.2.1 hstep.2.2).2 m (ih hma)
      exact this hw hm
    exact (block_finite ⟨-1, 1⟩ m).subset hsub

/-! Colour `i` finiteness -/

def InCompI (k : ℕ) (z : GaussianInt) : Prop :=
  if k = 2 then z = ⟨0, 1⟩ ∨ step^[2] z = ⟨-1, -1⟩
  else step^[k] z = ⟨-1, -1⟩

lemma adj8_i_nbr {y : GaussianInt} (hy : Reaches y ⟨0, 1⟩) (hadj : Adj8 ⟨0, 1⟩ y) :
    step^[2] y = ⟨-1, -1⟩ := by
  have hc : y - ⟨0, 1⟩ ∈ S9 := adj8_sub_mem_S9 hadj
  have hsum : y = ⟨0, 1⟩ + (y - ⟨0, 1⟩) := by ring
  rcases check_root_i hc (hsum ▸ hy) with h0 | h1
  · exfalso; apply hadj.1; rw [hsum, h0, add_zero]
  · rw [hsum, h1]; decide

lemma adj8_colorI_step {x y : GaussianInt} {k : ℕ}
    (hx : Reaches x ⟨0, 1⟩) (hy : Reaches y ⟨0, 1⟩) (hadj : Adj8 x y) (hkx : InCompI k x) :
    InCompI k y := by
  have hmain : ∀ m : ℕ, step^[m] x = ⟨-1, -1⟩ →
      (m = 2 ∧ y = ⟨0, 1⟩) ∨ step^[m] y = ⟨-1, -1⟩ := by
    intro m hm
    rcases (reaches_i_iff y).mp hy with rfl | ⟨n, hn⟩
    · have hx2 : step^[2] x = ⟨-1, -1⟩ := adj8_i_nbr hx (adj8_symm hadj)
      have hm2 := (stepN_root_unique not_mem_forbidden_roots.2.1 step_roots_mem_forbidden.2.1
        not_mem_forbidden_roots.2.1 step_roots_mem_forbidden.2.1 hm hx2).1
      exact Or.inl ⟨hm2, rfl⟩
    · by_cases hle : m ≤ n
      · have hsy : Reaches (step^[m] y) ⟨0, 1⟩ :=
          reaches_stepN_of_le not_mem_forbidden_roots.2.1 hle hn
            (reaches_of_eval 10 ⟨-1, -1⟩ ⟨0, 1⟩ (by decide))
        have hc : step^[m] y - ⟨-1, -1⟩ ∈ S9 := by rw [← hm]; exact stepN_sub_mem_S9 hadj m
        have hsum : step^[m] y = ⟨-1, -1⟩ + (step^[m] y - ⟨-1, -1⟩) := by ring
        have hc0 := check_root_110 hc (hsum ▸ hsy)
        exact Or.inr (by rw [hsum, hc0, add_zero])
      · have hlt : n ≤ m := by omega
        have hsx : Reaches (step^[n] x) ⟨0, 1⟩ :=
          reaches_stepN_of_le not_mem_forbidden_roots.2.1 hlt hm
            (reaches_of_eval 10 ⟨-1, -1⟩ ⟨0, 1⟩ (by decide))
        have hc : step^[n] x - ⟨-1, -1⟩ ∈ S9 := by
          rw [← hn]; exact stepN_sub_mem_S9 (adj8_symm hadj) n
        have hsum : step^[n] x = ⟨-1, -1⟩ + (step^[n] x - ⟨-1, -1⟩) := by ring
        have hc0 := check_root_110 hc (hsum ▸ hsx)
        have hnx : step^[n] x = ⟨-1, -1⟩ := by rw [hsum, hc0, add_zero]
        have hmn := (stepN_root_unique not_mem_forbidden_roots.2.1 step_roots_mem_forbidden.2.1
          not_mem_forbidden_roots.2.1 step_roots_mem_forbidden.2.1 hm hnx).1
        exact Or.inr (by rwa [hmn])
  unfold InCompI at hkx ⊢
  split_ifs at hkx ⊢ with hk2
  · subst hk2
    rcases hkx with rfl | hm
    · exact Or.inr (adj8_i_nbr hy hadj)
    · rcases hmain 2 hm with ⟨_, hy0⟩ | hy2
      · exact Or.inl hy0
      · exact Or.inr hy2
  · rcases hmain k hkx with ⟨hk2', _⟩ | hyk
    · exact absurd hk2' hk2
    · exact hyk

lemma finite_comp8_colorI (z : GaussianInt) (hz : Reaches z ⟨0, 1⟩) :
    (CompOf Adj8 ⟨0, 1⟩ z).Finite := by
  have hex : ∃ k : ℕ, InCompI k z := by
    rcases (reaches_i_iff z).mp hz with rfl | ⟨m, hm⟩
    · exact ⟨2, by simp [InCompI]⟩
    · refine ⟨m, ?_⟩
      unfold InCompI
      split_ifs with h
      · subst h; exact Or.inr hm
      · exact hm
  rcases hex with ⟨k, hkz⟩
  have hsub : CompOf Adj8 ⟨0, 1⟩ z ⊆ {w | InCompI k w} := by
    intro w hw
    have : ∀ {a b}, SameComp Adj8 ⟨0, 1⟩ a b → InCompI k a → InCompI k b := by
      intro a b hab
      induction hab with
      | refl => intro h; exact h
      | tail _ hstep ih =>
        intro hka; exact adj8_colorI_step hstep.1 hstep.2.1 hstep.2.2 (ih hka)
    exact this hw hkz
  have hfin : {w | InCompI k w}.Finite := by
    by_cases hk2 : k = 2
    · subst hk2
      have : {w | InCompI 2 w} = {⟨0, 1⟩} ∪ Block ⟨-1, -1⟩ 2 := by
        ext w; simp [InCompI, Block]
      rw [this]
      exact (Set.finite_singleton _).union (block_finite _ 2)
    · have : {w | InCompI k w} = Block ⟨-1, -1⟩ k := by
        ext w; simp [InCompI, hk2, Block]
      rw [this]
      exact block_finite _ k
  exact hfin.subset hsub

/-! Colour `-i` finiteness -/

def InCompNegI : ℕ → GaussianInt → Prop
  | 0, z => z = ⟨0, -1⟩
  | 1, z => z = ⟨1, 1⟩ ∨ z = ⟨2, 1⟩
  | m + 2, z => step^[m + 1] z = ⟨2, 1⟩ ∨ step^[m] z = ⟨-2, 0⟩

lemma inCompNegI_exists {z : GaussianInt} (hz : Reaches z ⟨0, -1⟩) :
    ∃ k : ℕ, InCompNegI k z := by
  rcases (reaches_neg_i_iff z).mp hz with rfl | rfl | ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · cases m with
    | zero => exact ⟨1, Or.inr hm⟩
    | succ m => exact ⟨m + 2, Or.inl hm⟩
  · exact ⟨m + 2, Or.inr hm⟩

lemma inCompNegI_unique {z : GaussianInt} {k₁ k₂ : ℕ}
    (h₁ : InCompNegI k₁ z) (h₂ : InCompNegI k₂ z) : k₁ = k₂ := by
  have hforb0 : (⟨0, -1⟩ : GaussianInt) ∈ Forbidden := by simp [Forbidden]
  have hforb1 : (⟨1, 1⟩ : GaussianInt) ∈ Forbidden := by simp [Forbidden]
  have hnot21 := not_mem_forbidden_roots.2.2.1
  have hst21 := step_roots_mem_forbidden.2.2.1
  have hnotm2 := not_mem_forbidden_roots.2.2.2.1
  have hstm2 := step_roots_mem_forbidden.2.2.2.1
  have hne_roots : (⟨2, 1⟩ : GaussianInt) ≠ ⟨-2, 0⟩ := by decide
  cases k₁ with
  | zero =>
    cases k₂ with
    | zero => rfl
    | succ k₂ =>
      cases k₂ with
      | zero =>
        simp only [InCompNegI] at h₁ h₂; subst h₁
        rcases h₂ with h | h <;> exact absurd h (by decide)
      | succ m =>
        simp only [InCompNegI] at h₁ h₂; subst h₁
        rcases h₂ with h | h
        · exact absurd (h ▸ stepN_mem_forbidden (m + 1) hforb0) hnot21
        · exact absurd (h ▸ stepN_mem_forbidden m hforb0) hnotm2
  | succ k₁ =>
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero =>
        simp only [InCompNegI] at h₁ h₂; subst h₂
        rcases h₁ with h | h <;> exact absurd h (by decide)
      | succ k₂ =>
        cases k₂ with
        | zero => rfl
        | succ m =>
          simp only [InCompNegI] at h₁ h₂
          rcases h₁ with rfl | rfl
          · rcases h₂ with h | h
            · exact absurd (h ▸ stepN_mem_forbidden (m + 1) hforb1) hnot21
            · exact absurd (h ▸ stepN_mem_forbidden m hforb1) hnotm2
          · rcases h₂ with h | h
            · have := (stepN_root_unique hnot21 hst21 hnot21 hst21 (m := 0) rfl h).1; omega
            · have := (stepN_root_unique hnot21 hst21 hnotm2 hstm2 (m := 0) rfl h).2
              exact absurd this hne_roots
    | succ m₁ =>
      cases k₂ with
      | zero =>
        simp only [InCompNegI] at h₁ h₂; subst h₂
        rcases h₁ with h | h
        · exact absurd (h ▸ stepN_mem_forbidden (m₁ + 1) hforb0) hnot21
        · exact absurd (h ▸ stepN_mem_forbidden m₁ hforb0) hnotm2
      | succ k₂ =>
        cases k₂ with
        | zero =>
          simp only [InCompNegI] at h₁ h₂
          rcases h₂ with rfl | rfl
          · rcases h₁ with h | h
            · exact absurd (h ▸ stepN_mem_forbidden (m₁ + 1) hforb1) hnot21
            · exact absurd (h ▸ stepN_mem_forbidden m₁ hforb1) hnotm2
          · rcases h₁ with h | h
            · have := (stepN_root_unique hnot21 hst21 hnot21 hst21 h (n := 0) rfl).1; omega
            · have := (stepN_root_unique hnotm2 hstm2 hnot21 hst21 h (n := 0) rfl).2
              exact absurd this.symm hne_roots
        | succ m₂ =>
          simp only [InCompNegI] at h₁ h₂
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
          · have := (stepN_root_unique hnot21 hst21 hnot21 hst21 h₁ h₂).1; omega
          · exact absurd (stepN_root_unique hnot21 hst21 hnotm2 hstm2 h₁ h₂).2 hne_roots
          · exact absurd (stepN_root_unique hnotm2 hstm2 hnot21 hst21 h₁ h₂).2.symm hne_roots
          · have := (stepN_root_unique hnotm2 hstm2 hnotm2 hstm2 h₁ h₂).1; omega

lemma adj8_colorNegI_step {x y : GaussianInt} {k : ℕ}
    (hx : Reaches x ⟨0, -1⟩) (hy : Reaches y ⟨0, -1⟩) (hadj : Adj8 x y) (hkx : InCompNegI k x) :
    InCompNegI k y := by
  have hnot21 := not_mem_forbidden_roots.2.2.1
  have hnotm2 := not_mem_forbidden_roots.2.2.2.1
  have h21r : Reaches ⟨2, 1⟩ ⟨0, -1⟩ := reaches_of_eval 10 ⟨2, 1⟩ ⟨0, -1⟩ (by decide)
  have hm2r : Reaches ⟨-2, 0⟩ ⟨0, -1⟩ := reaches_of_eval 10 ⟨-2, 0⟩ ⟨0, -1⟩ (by decide)
  -- Helper: from `step^[m] a = ⟨2, 1⟩` and `step^[m] b` reaching `-i`, deduce `a, b` share `InCompNegI`
  have hfrom21 : ∀ a b m, step^[m] a = ⟨2, 1⟩ → Reaches b ⟨0, -1⟩ →
      Reaches (step^[m] b) ⟨0, -1⟩ → Adj8 a b →
      ∃ j, InCompNegI j a ∧ InCompNegI j b := by
    intro a b m hma hb hsb hab
    have hc : step^[m] b - ⟨2, 1⟩ ∈ S9 := by rw [← hma]; exact stepN_sub_mem_S9 hab m
    have hsum : step^[m] b = ⟨2, 1⟩ + (step^[m] b - ⟨2, 1⟩) := by ring
    rcases check_root_1111 hc (hsum ▸ hsb) with h0 | h1
    · have hmb : step^[m] b = ⟨2, 1⟩ := by rw [hsum, h0, add_zero]
      cases m with
      | zero => exact ⟨1, Or.inr hma, Or.inr hmb⟩
      | succ m => exact ⟨m + 2, Or.inl hma, Or.inl hmb⟩
    · have hmb : step^[m] b = ⟨1, 1⟩ := by rw [hsum, h1]; decide
      cases m with
      | zero => exact ⟨1, Or.inr hma, Or.inl hmb⟩
      | succ m =>
        rw [Function.iterate_succ_apply'] at hmb
        rcases preimage_step (step^[m] b) ⟨1, 1⟩ hmb with hm0 | hm1
        · have heq : step^[m] b = ⟨-2, 0⟩ := by rw [hm0]; decide
          exact ⟨m + 2, Or.inl hma, Or.inr heq⟩
        · exfalso
          have heq : step^[m] b = -1 := by rw [hm1]; decide
          have hneg1 : Reaches b (-1) := (reaches_neg_one_iff b).mpr ⟨m, heq⟩
          exact not_reaches_of_reaches hneg1 (by decide) hb
  -- Helper: from `step^[m] a = ⟨-2, 0⟩` and `step^[m] b` reaching `-i`
  have hfromm2 : ∀ a b m, step^[m] a = ⟨-2, 0⟩ → Reaches (step^[m] b) ⟨0, -1⟩ → Adj8 a b →
      ∃ j, InCompNegI j a ∧ InCompNegI j b := by
    intro a b m hma hsb hab
    have hc : step^[m] b - ⟨-2, 0⟩ ∈ S9 := by rw [← hma]; exact stepN_sub_mem_S9 hab m
    have hsum : step^[m] b = ⟨-2, 0⟩ + (step^[m] b - ⟨-2, 0⟩) := by ring
    rcases check_root_11100 hc (hsum ▸ hsb) with h0 | h1 | h2
    · exact ⟨m + 2, Or.inr hma, Or.inr (by rw [hsum, h0, add_zero])⟩
    · have hmb : step^[m] b = ⟨-2, 1⟩ := by rw [hsum, h1]; decide
      have hmb' : step^[m + 1] b = ⟨2, 1⟩ := by
        rw [Function.iterate_succ_apply', hmb]; decide
      exact ⟨m + 2, Or.inr hma, Or.inl hmb'⟩
    · have hmb : step^[m] b = ⟨-3, 1⟩ := by rw [hsum, h2]; decide
      have hmb' : step^[m + 1] b = ⟨2, 1⟩ := by
        rw [Function.iterate_succ_apply', hmb]; decide
      exact ⟨m + 2, Or.inr hma, Or.inl hmb'⟩
  -- Now show `∃ j, InCompNegI j x ∧ InCompNegI j y`, then use uniqueness!
  suffices hsame : ∃ j, InCompNegI j x ∧ InCompNegI j y by
    rcases hsame with ⟨j, hjx, hjy⟩
    have hkj := inCompNegI_unique hkx hjx
    rwa [hkj]
  -- Handle `x` or `y` equal to `⟨0, -1⟩` or `⟨1, 1⟩`
  have hne_neg_i : ∀ a b, Reaches b ⟨0, -1⟩ → Adj8 a b → a ≠ ⟨0, -1⟩ := by
    intro a b hb hab ha; subst ha
    have hc : b - ⟨0, -1⟩ ∈ S9 := adj8_sub_mem_S9 hab
    have hsum : b = ⟨0, -1⟩ + (b - ⟨0, -1⟩) := by ring
    have hc0 := check_root_neg_i hc (hsum ▸ hb)
    exact hab.1 (by rw [hsum, hc0, add_zero])
  have h11_case : ∀ a b, Reaches b ⟨0, -1⟩ → Adj8 a b → a = ⟨1, 1⟩ → b = ⟨2, 1⟩ := by
    intro a b hb hab ha; subst ha
    have hc : b - ⟨1, 1⟩ ∈ S9 := adj8_sub_mem_S9 hab
    have hsum : b = ⟨1, 1⟩ + (b - ⟨1, 1⟩) := by ring
    rcases check_root_1110 hc (hsum ▸ hb) with h0 | h1
    · exact absurd (by rw [hsum, h0, add_zero]) hab.1
    · rw [hsum, h1]; decide
  rcases (reaches_neg_i_iff x).mp hx with hx0 | hx1 | ⟨m, hmx⟩ | ⟨m, hmx⟩
  · exact absurd hx0 (hne_neg_i x y hy hadj)
  · exact ⟨1, Or.inl hx1, Or.inr (h11_case x y hy hadj hx1)⟩
  · rcases (reaches_neg_i_iff y).mp hy with hy0 | hy1 | ⟨n, hny⟩ | ⟨n, hny⟩
    · exact absurd hy0 (hne_neg_i y x hx (adj8_symm hadj))
    · exact ⟨1, Or.inr (h11_case y x hx (adj8_symm hadj) hy1), Or.inl hy1⟩
    · by_cases hle : m ≤ n
      · exact hfrom21 x y m hmx hy (reaches_stepN_of_le hnot21 hle hny h21r) hadj
      · obtain ⟨j, hjy, hjx⟩ :=
          hfrom21 y x n hny hx (reaches_stepN_of_le hnot21 (by omega) hmx h21r) (adj8_symm hadj)
        exact ⟨j, hjx, hjy⟩
    · by_cases hle : m ≤ n
      · exact hfrom21 x y m hmx hy (reaches_stepN_of_le hnotm2 hle hny hm2r) hadj
      · obtain ⟨j, hjy, hjx⟩ :=
          hfromm2 y x n hny (reaches_stepN_of_le hnot21 (by omega) hmx h21r) (adj8_symm hadj)
        exact ⟨j, hjx, hjy⟩
  · rcases (reaches_neg_i_iff y).mp hy with hy0 | hy1 | ⟨n, hny⟩ | ⟨n, hny⟩
    · exact absurd hy0 (hne_neg_i y x hx (adj8_symm hadj))
    · exact ⟨1, Or.inr (h11_case y x hx (adj8_symm hadj) hy1), Or.inl hy1⟩
    · by_cases hle : m ≤ n
      · exact hfromm2 x y m hmx (reaches_stepN_of_le hnot21 hle hny h21r) hadj
      · obtain ⟨j, hjy, hjx⟩ :=
          hfrom21 y x n hny hx (reaches_stepN_of_le hnotm2 (by omega) hmx hm2r) (adj8_symm hadj)
        exact ⟨j, hjx, hjy⟩
    · by_cases hle : m ≤ n
      · exact hfromm2 x y m hmx (reaches_stepN_of_le hnotm2 hle hny hm2r) hadj
      · obtain ⟨j, hjy, hjx⟩ :=
          hfromm2 y x n hny (reaches_stepN_of_le hnotm2 (by omega) hmx hm2r) (adj8_symm hadj)
        exact ⟨j, hjx, hjy⟩

lemma finite_comp8_colorNegI (z : GaussianInt) (hz : Reaches z ⟨0, -1⟩) :
    (CompOf Adj8 ⟨0, -1⟩ z).Finite := by
  rcases inCompNegI_exists hz with ⟨k, hkz⟩
  have hsub : CompOf Adj8 ⟨0, -1⟩ z ⊆ {w | InCompNegI k w} := by
    intro w hw
    have : ∀ {a b}, SameComp Adj8 ⟨0, -1⟩ a b → InCompNegI k a → InCompNegI k b := by
      intro a b hab
      induction hab with
      | refl => intro h; exact h
      | tail _ hstep ih =>
        intro hka; exact adj8_colorNegI_step hstep.1 hstep.2.1 hstep.2.2 (ih hka)
    exact this hw hkz
  have hfin : {w | InCompNegI k w}.Finite := by
    cases k with
    | zero =>
      have : {w | InCompNegI 0 w} = {⟨0, -1⟩} := by ext w; rfl
      rw [this]; exact Set.finite_singleton _
    | succ k =>
      cases k with
      | zero =>
        have : {w | InCompNegI 1 w} = {⟨1, 1⟩, ⟨2, 1⟩} := by
          ext w; simp [InCompNegI]
        rw [this]; exact (Set.finite_singleton _).union (Set.finite_singleton _)
      | succ m =>
        have : {w | InCompNegI (m + 2) w} = Block ⟨2, 1⟩ (m + 1) ∪ Block ⟨-2, 0⟩ m := by
          ext w; simp [InCompNegI, Block]
        rw [this]; exact (block_finite _ _).union (block_finite _ _)
  exact hfin.subset hsub

lemma finite_comps_three_colors :
    ∀ u ∈ ({(1 : GaussianInt), ⟨0, 1⟩, ⟨0, -1⟩} : Set GaussianInt),
      ∀ z : GaussianInt, Reaches z u →
        (CompOf Adj4 u z).Finite ∧ (CompOf Adj8 u z).Finite := by
  intro u hu z hz
  have h8 : (CompOf Adj8 u z).Finite := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact finite_comp8_color1 z hz
    · exact finite_comp8_colorI z hz
    · exact finite_comp8_colorNegI z hz
  have hsub : CompOf Adj4 u z ⊆ CompOf Adj8 u z :=
    fun _ hw => sameComp_adj4_imp_adj8 hw
  exact ⟨h8.subset hsub, h8⟩

/-! Section 5: Block connectedness and the 3 infinite components of colour `-1` -/

def bridgeF : ℕ → GaussianInt
  | 0 => 0
  | k + 1 => b * (b * bridgeF k) + 1

lemma bridgeF_spec (k : ℕ) :
    step^[2 * k + 1] (bridgeF k) = 0 ∧ step^[2 * k + 1] (bridgeF k + ⟨0, 1⟩) = 1 := by
  induction k with
  | zero => constructor <;> decide
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hst1 : step^[2] (bridgeF (k + 1)) = bridgeF k := by
      simp only [bridgeF, Function.iterate_succ_apply, Function.iterate_zero_apply]
      rw [step_b_add_one, step_b]
    have hst2 : step^[2] (bridgeF (k + 1) + ⟨0, 1⟩) = bridgeF k + ⟨0, 1⟩ := by
      simp only [bridgeF, Function.iterate_succ_apply, Function.iterate_zero_apply]
      have hs1 : step (b * (b * bridgeF k) + 1 + ⟨0, 1⟩) = b * bridgeF k + ⟨0, -1⟩ := by
        have : b * (b * bridgeF k) + 1 + ⟨0, 1⟩ = ⟨1, 1⟩ + (b * bridgeF k) * b := by
          apply Zsqrtd.ext <;> simp [b] <;> ring
        rw [this, step_add_mul_b]
        have : step ⟨1, 1⟩ = ⟨0, -1⟩ := by decide
        rw [this]; ring
      rw [hs1]
      have hs2 : step (b * bridgeF k + ⟨0, -1⟩) = bridgeF k + ⟨0, 1⟩ := by
        have : b * bridgeF k + ⟨0, -1⟩ = ⟨0, -1⟩ + bridgeF k * b := by ring
        rw [this, step_add_mul_b]
        have : step ⟨0, -1⟩ = ⟨0, 1⟩ := by decide
        rw [this]; ring
      exact hs2
    constructor
    · rw [h2, Function.iterate_add_apply, hst1]; exact ih.1
    · rw [h2, Function.iterate_add_apply, hst2]; exact ih.2

def bridgeX (m : ℕ) : GaussianInt :=
  match m with
  | 0 => 0
  | m' + 1 => if m' % 2 = 0 then bridgeF (m' / 2) else b * bridgeF (m' / 2)

def bridgeC (m : ℕ) : GaussianInt :=
  match m with
  | 0 => 1
  | m' + 1 => if m' % 2 = 0 then ⟨0, 1⟩ else ⟨0, -1⟩

lemma bridge_spec (m : ℕ) :
    step^[m] (bridgeX m) = 0 ∧
    step^[m] (bridgeX m + bridgeC m) = 1 ∧
    bridgeC m ∈ units := by
  cases m with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    rw [mem_units]; decide
  | succ m' =>
    unfold bridgeX bridgeC
    by_cases hpar : m' % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hm : m' + 1 = 2 * (m' / 2) + 1 := by omega
      rw [hm]
      refine ⟨(bridgeF_spec (m' / 2)).1, (bridgeF_spec (m' / 2)).2, ?_⟩
      rw [mem_units]; decide
    · simp only [hpar, ↓reduceIte]
      have hm : m' + 1 = (2 * (m' / 2) + 1) + 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hm, Function.iterate_succ_apply, step_b]
        exact (bridgeF_spec (m' / 2)).1
      · rw [hm, Function.iterate_succ_apply]
        have hst : step (b * bridgeF (m' / 2) + ⟨0, -1⟩) = bridgeF (m' / 2) + ⟨0, 1⟩ := by
          have : b * bridgeF (m' / 2) + ⟨0, -1⟩ = ⟨0, -1⟩ + bridgeF (m' / 2) * b := by ring
          rw [this, step_add_mul_b]
          have : step ⟨0, -1⟩ = ⟨0, 1⟩ := by decide
          rw [this]; ring
        rw [hst]
        exact (bridgeF_spec (m' / 2)).2
      · rw [mem_units]; decide

lemma adj4_add_right (x y c : GaussianInt) : Adj4 (x + c) (y + c) ↔ Adj4 x y := by
  unfold Adj4
  simp

lemma adj4_sub_right (x y c : GaussianInt) : Adj4 (x - c) (y - c) ↔ Adj4 x y := by
  unfold Adj4
  simp

lemma block0_adj4_connected (m : ℕ) :
    ∀ x y : GaussianInt, step^[m] x = 0 → step^[m] y = 0 →
      Relation.ReflTransGen (fun p q => step^[m] p = 0 ∧ step^[m] q = 0 ∧ Adj4 p q) x y := by
  induction m with
  | zero =>
    intro x y hx hy
    simp only [Function.iterate_zero_apply] at hx hy
    rw [hx, hy]
  | succ m ih =>
    intro x y hx hy
    have hlift0 : ∀ p q,
        Relation.ReflTransGen (fun u v => step^[m] u = 0 ∧ step^[m] v = 0 ∧ Adj4 u v) p q →
        Relation.ReflTransGen (fun u v => step^[m + 1] u = 0 ∧ step^[m + 1] v = 0 ∧ Adj4 u v)
          p q := by
      intro p q hpq
      induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ huv ih' =>
        refine Relation.ReflTransGen.tail ih' ⟨?_, ?_, huv.2.2⟩
        · rw [Function.iterate_succ_apply', huv.1, step_zero]
        · rw [Function.iterate_succ_apply', huv.2.1, step_zero]
    have hlift1 : ∀ p q,
        Relation.ReflTransGen (fun u v => step^[m] u = 0 ∧ step^[m] v = 0 ∧ Adj4 u v) p q →
        Relation.ReflTransGen (fun u v => step^[m + 1] u = 0 ∧ step^[m + 1] v = 0 ∧ Adj4 u v)
          (p + b ^ m) (q + b ^ m) := by
      intro p q hpq
      induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ hst ih' =>
        refine Relation.ReflTransGen.tail ih' ⟨?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply']
          have := stepN_add_mul_b_pow m u 1
          simp only [one_mul] at this
          rw [this, hst.1, zero_add]; decide
        · rw [Function.iterate_succ_apply']
          have := stepN_add_mul_b_pow m v 1
          simp only [one_mul] at this
          rw [this, hst.2.1, zero_add]; decide
        · exact (adj4_add_right u v (b ^ m)).mpr hst.2.2
    -- Every element in Block 0 (m+1) connects to `bridgeX m`
    have hto_bridge : ∀ z, step^[m + 1] z = 0 →
        Relation.ReflTransGen (fun u v => step^[m + 1] u = 0 ∧ step^[m + 1] v = 0 ∧ Adj4 u v)
          z (bridgeX m) := by
      intro z hz
      rw [Function.iterate_succ_apply'] at hz
      have h01 : step^[m] z = 0 ∨ step^[m] z = 1 := by
        rcases preimage_step (step^[m] z) 0 hz with h0 | h1
        · left; simpa using h0
        · right; simpa using h1
      rcases bridge_spec m with ⟨hbx0, hbx1, hbc⟩
      rcases h01 with hz0 | hz1
      · exact hlift0 z (bridgeX m) (ih z (bridgeX m) hz0 hbx0)
      · have hz' : step^[m] (z - b ^ m) = 0 := by
          have := stepN_add_mul_b_pow m (z - b ^ m) 1
          simp only [one_mul, sub_add_cancel] at this
          rw [hz1] at this
          exact add_right_cancel (b := (1 : GaussianInt)) (by simpa using this.symm)
        have hbc' : step^[m] ((bridgeX m + bridgeC m) - b ^ m) = 0 := by
          have := stepN_add_mul_b_pow m ((bridgeX m + bridgeC m) - b ^ m) 1
          simp only [one_mul, sub_add_cancel] at this
          rw [hbx1] at this
          exact add_right_cancel (b := (1 : GaussianInt)) (by simpa using this.symm)
        have hpath1 := hlift1 _ _ (ih _ _ hz' hbc')
        simp only [sub_add_cancel] at hpath1
        have hstep_br :
            step^[m + 1] (bridgeX m + bridgeC m) = 0 ∧
            step^[m + 1] (bridgeX m) = 0 ∧
            Adj4 (bridgeX m + bridgeC m) (bridgeX m) := by
          refine ⟨?_, ?_, adj4_symm (adj4_of_sub_mem_units (by simpa using hbc))⟩
          · rw [Function.iterate_succ_apply', hbx1]; decide
          · rw [Function.iterate_succ_apply', hbx0, step_zero]
        exact Relation.ReflTransGen.tail hpath1 hstep_br
    have hpx := hto_bridge x hx
    have hpy := hto_bridge y hy
    have hsym_rel : ∀ p q,
        Relation.ReflTransGen (fun u v => step^[m + 1] u = 0 ∧ step^[m + 1] v = 0 ∧ Adj4 u v) p q →
        Relation.ReflTransGen (fun u v => step^[m + 1] u = 0 ∧ step^[m + 1] v = 0 ∧ Adj4 u v) q p := by
      intro p q hpq
      induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih' =>
        exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, adj4_symm hst.2.2⟩ ih'
    exact hpx.trans (hsym_rel _ _ hpy)

lemma block_neg1_connected (m : ℕ) {x y : GaussianInt}
    (hx : step^[m] x = -1) (hy : step^[m] y = -1) :
    SameComp Adj4 (-1) x y := by
  have hx0 : step^[m] (x + b ^ m) = 0 := by
    have := stepN_add_mul_b_pow m x 1
    simp only [one_mul] at this
    rw [this, hx]; ring
  have hy0 : step^[m] (y + b ^ m) = 0 := by
    have := stepN_add_mul_b_pow m y 1
    simp only [one_mul] at this
    rw [this, hy]; ring
  have hpath := block0_adj4_connected m (x + b ^ m) (y + b ^ m) hx0 hy0
  have hshift : ∀ p q,
      Relation.ReflTransGen (fun u v => step^[m] u = 0 ∧ step^[m] v = 0 ∧ Adj4 u v) p q →
      SameComp Adj4 (-1) (p - b ^ m) (q - b ^ m) := by
    intro p q hpq
    induction hpq with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ hst ih' =>
      refine Relation.ReflTransGen.tail ih' ⟨?_, ?_, ?_⟩
      · rw [reaches_neg_one_iff]
        refine ⟨m, ?_⟩
        have := stepN_add_mul_b_pow m u (-1)
        simpa [sub_eq_add_neg, hst.1] using this
      · rw [reaches_neg_one_iff]
        refine ⟨m, ?_⟩
        have := stepN_add_mul_b_pow m v (-1)
        simpa [sub_eq_add_neg, hst.2.1] using this
      · exact (adj4_sub_right u v (b ^ m)).mpr hst.2.2
  have hres := hshift _ _ hpath
  simpa using hres

lemma block_neg1_step3 (n : ℕ) :
    SameComp Adj4 (-1) (-(b ^ (n + 1))) (-(b ^ (n + 4))) := by
  rcases bridge_spec n with ⟨hbx0, hbx1, hbc⟩
  set p : GaussianInt := bridgeX n + ⟨2, -1⟩ * b ^ n
  set q : GaussianInt := p + bridgeC n
  have hp_n : step^[n] p = ⟨2, -1⟩ := by
    dsimp [p]; rw [stepN_add_mul_b_pow, hbx0, zero_add]
  have hp_n1 : step^[n + 1] p = -1 := by
    rw [Function.iterate_succ_apply', hp_n]; decide
  have hq_n : step^[n] q = ⟨3, -1⟩ := by
    have hq_eq : q = (bridgeX n + bridgeC n) + ⟨2, -1⟩ * b ^ n := by dsimp [q, p]; ring
    rw [hq_eq, stepN_add_mul_b_pow, hbx1]; decide
  have hq_n4 : step^[n + 4] q = -1 := by
    have hadd : n + 4 = 4 + n := by omega
    rw [hadd, Function.iterate_add_apply, hq_n]; decide
  have h1 : SameComp Adj4 (-1) (-(b ^ (n + 1))) p :=
    block_neg1_connected (n + 1) (stepN_neg_b_pow (n + 1)) hp_n1
  have h2 : SameComp Adj4 (-1) p q := by
    refine Relation.ReflTransGen.single ⟨?_, ?_, ?_⟩
    · exact (reaches_neg_one_iff p).mpr ⟨n + 1, hp_n1⟩
    · exact (reaches_neg_one_iff q).mpr ⟨n + 4, hq_n4⟩
    · exact adj4_of_sub_mem_units (by dsimp [q]; simpa using hbc)
  have h3 : SameComp Adj4 (-1) q (-(b ^ (n + 4))) :=
    block_neg1_connected (n + 4) hq_n4 (stepN_neg_b_pow (n + 4))
  exact (h1.trans h2).trans h3

lemma neg_b_pow_sameComp4_0 (k : ℕ) (hk : 1 ≤ k) :
    SameComp Adj4 (-1) (-(b ^ (3 * k))) (-(b ^ 3)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
    have hstep : SameComp Adj4 (-1) (-(b ^ (3 * (1 + j)))) (-(b ^ (3 * (1 + (j + 1))))) := by
      have h1 : 3 * (1 + j) = (3 * j + 2) + 1 := by omega
      have h2 : 3 * (1 + (j + 1)) = (3 * j + 2) + 4 := by omega
      rw [h1, h2]
      exact block_neg1_step3 (3 * j + 2)
    exact (sameComp_symm (fun _ _ => adj4_symm) hstep).trans ih

lemma neg_b_pow_sameComp4_1 (k : ℕ) :
    SameComp Adj4 (-1) (-(b ^ (3 * k + 1))) (-b) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_one]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : SameComp Adj4 (-1) (-(b ^ (3 * k + 1))) (-(b ^ (3 * (k + 1) + 1))) := by
      have h2 : 3 * (k + 1) + 1 = (3 * k) + 4 := by omega
      rw [h2]
      exact block_neg1_step3 (3 * k)
    exact (sameComp_symm (fun _ _ => adj4_symm) hstep).trans ih

lemma neg_b_pow_sameComp4_2 (k : ℕ) :
    SameComp Adj4 (-1) (-(b ^ (3 * k + 2))) (-(b ^ 2)) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : SameComp Adj4 (-1) (-(b ^ (3 * k + 2))) (-(b ^ (3 * (k + 1) + 2))) := by
      have h1 : 3 * k + 2 = (3 * k + 1) + 1 := by omega
      have h2 : 3 * (k + 1) + 2 = (3 * k + 1) + 4 := by omega
      rw [h1, h2]
      exact block_neg1_step3 (3 * k + 1)
    exact (sameComp_symm (fun _ _ => adj4_symm) hstep).trans ih

/-! The mod-3 invariant for colour `-1` under `Adj8` (hence also `Adj4`). -/

lemma adj8_neg_one_mod3 {x y : GaussianInt} {m n : ℕ}
    (hm : step^[m] x = -1) (hn : step^[n] y = -1) (hadj : Adj8 x y) :
    m % 3 = n % 3 := by
  have hnot := not_mem_forbidden_roots.2.2.2.2
  have hst := step_roots_mem_forbidden.2.2.2.2
  have hr : Reaches (-1) (-1) := reaches_of_eval 10 (-1) (-1) (by decide)
  have hdir : ∀ a b p q, step^[p] a = -1 → step^[q] b = -1 → p ≤ q → Adj8 a b →
      p % 3 = q % 3 := by
    intro a b p q hp hq hpq hab
    have hsb : Reaches (step^[p] b) (-1) := reaches_stepN_of_le hnot hpq hq hr
    have hc : step^[p] b - (-1) ∈ S9 := by rw [← hp]; exact stepN_sub_mem_S9 hab p
    have hsum : step^[p] b = -1 + (step^[p] b - (-1)) := by ring
    rcases check_root_neg_one hc (hsum ▸ hsb) with h0 | h1
    · have hpb : step^[p] b = -1 := by rw [hsum, h0, add_zero]
      have heq := (stepN_root_unique hnot hst hnot hst hpb hq).1
      rw [heq]
    · have hpb : step^[p] b = ⟨-2, -1⟩ := by rw [hsum, h1]; decide
      have hpb3 : step^[p + 3] b = -1 := by
        have : p + 3 = 3 + p := by omega
        rw [this, Function.iterate_add_apply, hpb]; decide
      have heq := (stepN_root_unique hnot hst hnot hst hpb3 hq).1
      omega
  by_cases hle : m ≤ n
  · exact hdir x y m n hm hn hle hadj
  · exact (hdir y x n m hn hm (by omega) (adj8_symm hadj)).symm

lemma sameComp8_neg_one_mod3 {x y : GaussianInt} {m n : ℕ}
    (hm : step^[m] x = -1) (hn : step^[n] y = -1) (h : SameComp Adj8 (-1) x y) :
    m % 3 = n % 3 := by
  have hgen : ∀ {a b}, SameComp Adj8 (-1) a b →
      ∀ p q, step^[p] a = -1 → step^[q] b = -1 → p % 3 = q % 3 := by
    intro a b hab
    induction hab with
    | refl =>
      intro p q hp hq
      have heq := (stepN_root_unique not_mem_forbidden_roots.2.2.2.2
        step_roots_mem_forbidden.2.2.2.2 not_mem_forbidden_roots.2.2.2.2
        step_roots_mem_forbidden.2.2.2.2 hp hq).1
      rw [heq]
    | tail _ hstep ih =>
      intro p q hp hq
      rcases (reaches_neg_one_iff _).mp hstep.1 with ⟨r, hr⟩
      exact (ih p r hp hr).trans (adj8_neg_one_mod3 hr hq hstep.2.2)
  exact hgen h m n hm hn

lemma comp4_neg_one_singleton : CompOf Adj4 (-1) (-1) = {-1} := by
  ext w
  simp only [CompOf, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hw
    rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨y, hstep, _⟩
    · rfl
    · exfalso
      have hu : y - (-1 : GaussianInt) ∈ units := adj4_sub_mem_units hstep.2.2
      have hsum : y = (-1 : GaussianInt) + (y - (-1 : GaussianInt)) := by ring
      rw [mem_units] at hu
      have hreach := hstep.2.1
      have hc : y - (-1 : GaussianInt) ∈ S9 := adj8_sub_mem_S9 (adj4_imp_adj8 hstep.2.2)
      rcases check_root_neg_one hc (by rw [← hsum]; exact hreach) with h0 | h1
      · rw [h0] at hu; simp at hu
      · rw [h1] at hu; simp at hu
  · rintro rfl
    exact Relation.ReflTransGen.refl

lemma sameComp8_neg_one_neg_b3 : SameComp Adj8 (-1) (-1) (-(b ^ 3)) := by
  have h1 : SameComp Adj8 (-1) (-1) ⟨-2, -1⟩ := by
    refine Relation.ReflTransGen.single ⟨reaches_of_eval 10 (-1) (-1) (by decide),
      reaches_of_eval 10 ⟨-2, -1⟩ (-1) (by decide), ?_⟩
    refine ⟨by decide, ?_, ?_⟩ <;> decide
  have h2 : SameComp Adj8 (-1) ⟨-2, -1⟩ (-(b ^ 3)) :=
    sameComp_adj4_imp_adj8 (block_neg1_connected 3 (by decide) (stepN_neg_b_pow 3))
  exact h1.trans h2

lemma neg_b_pow_inj : Function.Injective (fun m : ℕ => -(b ^ m)) := by
  intro m n h
  dsimp only at h
  have hm := stepN_neg_b_pow m
  have hn := stepN_neg_b_pow n
  rw [h] at hm
  exact (stepN_root_unique not_mem_forbidden_roots.2.2.2.2 step_roots_mem_forbidden.2.2.2.2
    not_mem_forbidden_roots.2.2.2.2 step_roots_mem_forbidden.2.2.2.2 hm hn).1

lemma infinite_comp4_neg1 :
    (CompOf Adj4 (-1) (-(b ^ 3))).Infinite ∧
    (CompOf Adj4 (-1) (-b)).Infinite ∧
    (CompOf Adj4 (-1) (-(b ^ 2))).Infinite := by
  refine ⟨?_, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => -(b ^ (3 * (k + 1)))) ?_ ?_
    · intro k₁ k₂ h
      have := neg_b_pow_inj h; omega
    · intro k
      exact sameComp_symm (fun _ _ => adj4_symm) (neg_b_pow_sameComp4_0 (k + 1) (by omega))
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => -(b ^ (3 * k + 1))) ?_ ?_
    · intro k₁ k₂ h
      have := neg_b_pow_inj h; omega
    · intro k
      exact sameComp_symm (fun _ _ => adj4_symm) (neg_b_pow_sameComp4_1 k)
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => -(b ^ (3 * k + 2))) ?_ ?_
    · intro k₁ k₂ h
      have := neg_b_pow_inj h; omega
    · intro k
      exact sameComp_symm (fun _ _ => adj4_symm) (neg_b_pow_sameComp4_2 k)

lemma neg_one_classify_adj4 (z : GaussianInt) (hz : Reaches z (-1)) (hne : z ≠ -1) :
    SameComp Adj4 (-1) z (-(b ^ 3)) ∨
    SameComp Adj4 (-1) z (-b) ∨
    SameComp Adj4 (-1) z (-(b ^ 2)) := by
  rcases (reaches_neg_one_iff z).mp hz with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hm; exact hne hm
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left
    have hdiv : 1 ≤ m / 3 := by omega
    have heq : m = 3 * (m / 3) := by omega
    rw [heq] at hm
    exact (block_neg1_connected (3 * (m / 3)) hm (stepN_neg_b_pow _)).trans
      (neg_b_pow_sameComp4_0 (m / 3) hdiv)
  · right; left
    have heq : m = 3 * (m / 3) + 1 := by omega
    rw [heq] at hm
    exact (block_neg1_connected (3 * (m / 3) + 1) hm (stepN_neg_b_pow _)).trans
      (neg_b_pow_sameComp4_1 (m / 3))
  · right; right
    have heq : m = 3 * (m / 3) + 2 := by omega
    rw [heq] at hm
    exact (block_neg1_connected (3 * (m / 3) + 2) hm (stepN_neg_b_pow _)).trans
      (neg_b_pow_sameComp4_2 (m / 3))

lemma neg_one_classify_adj8 (z : GaussianInt) (hz : Reaches z (-1)) :
    SameComp Adj8 (-1) z (-1) ∨
    SameComp Adj8 (-1) z (-b) ∨
    SameComp Adj8 (-1) z (-(b ^ 2)) := by
  by_cases hne : z = -1
  · left; rw [hne]; exact Relation.ReflTransGen.refl
  · rcases neg_one_classify_adj4 z hz hne with h0 | h1 | h2
    · left
      exact (sameComp_adj4_imp_adj8 h0).trans
        (sameComp_symm (fun _ _ => adj8_symm) sameComp8_neg_one_neg_b3)
    · right; left; exact sameComp_adj4_imp_adj8 h1
    · right; right; exact sameComp_adj4_imp_adj8 h2

lemma b_mul_cycle_adj4 :
    (∀ z : GaussianInt, SameComp Adj4 (-1) z (-(b ^ 3)) → SameComp Adj4 (-1) (b * z) (-b)) ∧
    (∀ z : GaussianInt, SameComp Adj4 (-1) z (-b) → SameComp Adj4 (-1) (b * z) (-(b ^ 2))) ∧
    (∀ z : GaussianInt, SameComp Adj4 (-1) z (-(b ^ 2)) → SameComp Adj4 (-1) (b * z) (-(b ^ 3))) := by
  have hreach_of : ∀ {z w}, Reaches w (-1) → SameComp Adj4 (-1) z w → Reaches z (-1) := by
    intro z w hw h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hst, _⟩
    · exact hw
    · exact hst.1
  have hr3 : Reaches (-(b ^ 3)) (-1) := (reaches_neg_one_iff _).mpr ⟨3, stepN_neg_b_pow 3⟩
  have hr1 : Reaches (-b) (-1) := (reaches_neg_one_iff _).mpr ⟨1, stepN_neg_b⟩
  have hr2 : Reaches (-(b ^ 2)) (-1) := (reaches_neg_one_iff _).mpr ⟨2, stepN_neg_b_pow 2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hrz := hreach_of hr3 hz
    rcases (reaches_neg_one_iff z).mp hrz with ⟨m, hm⟩
    have hm0 : m % 3 = 0 := sameComp8_neg_one_mod3 hm (stepN_neg_b_pow 3) (sameComp_adj4_imp_adj8 hz)
    have hbm : step^[m + 1] (b * z) = -1 := by rw [stepN_b_mul, hm]
    have heq : m + 1 = 3 * (m / 3) + 1 := by omega
    rw [heq] at hbm
    exact (block_neg1_connected _ hbm (stepN_neg_b_pow _)).trans (neg_b_pow_sameComp4_1 (m / 3))
  · intro z hz
    have hrz := hreach_of hr1 hz
    rcases (reaches_neg_one_iff z).mp hrz with ⟨m, hm⟩
    have hm1 : m % 3 = 1 :=
      sameComp8_neg_one_mod3 hm stepN_neg_b (sameComp_adj4_imp_adj8 hz)
    have hbm : step^[m + 1] (b * z) = -1 := by rw [stepN_b_mul, hm]
    have heq : m + 1 = 3 * (m / 3) + 2 := by omega
    rw [heq] at hbm
    exact (block_neg1_connected _ hbm (stepN_neg_b_pow _)).trans (neg_b_pow_sameComp4_2 (m / 3))
  · intro z hz
    have hrz := hreach_of hr2 hz
    rcases (reaches_neg_one_iff z).mp hrz with ⟨m, hm⟩
    have hm2 : m % 3 = 2 := sameComp8_neg_one_mod3 hm (stepN_neg_b_pow 2) (sameComp_adj4_imp_adj8 hz)
    have hbm : step^[m + 1] (b * z) = -1 := by rw [stepN_b_mul, hm]
    have heq : m + 1 = 3 * (m / 3 + 1) := by omega
    rw [heq] at hbm
    exact (block_neg1_connected _ hbm (stepN_neg_b_pow _)).trans
      (neg_b_pow_sameComp4_0 (m / 3 + 1) (by omega))

lemma b_mul_cycle_adj8 :
    (∀ z : GaussianInt, SameComp Adj8 (-1) z (-1) → SameComp Adj8 (-1) (b * z) (-b)) ∧
    (∀ z : GaussianInt, SameComp Adj8 (-1) z (-b) → SameComp Adj8 (-1) (b * z) (-(b ^ 2))) ∧
    (∀ z : GaussianInt, SameComp Adj8 (-1) z (-(b ^ 2)) → SameComp Adj8 (-1) (b * z) (-1)) := by
  have hreach_of : ∀ {z w}, Reaches w (-1) → SameComp Adj8 (-1) z w → Reaches z (-1) := by
    intro z w hw h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hst, _⟩
    · exact hw
    · exact hst.1
  have hr0 : Reaches (-1) (-1) := reaches_of_eval 10 (-1) (-1) (by decide)
  have hr1 : Reaches (-b) (-1) := (reaches_neg_one_iff _).mpr ⟨1, stepN_neg_b⟩
  have hr2 : Reaches (-(b ^ 2)) (-1) := (reaches_neg_one_iff _).mpr ⟨2, stepN_neg_b_pow 2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hrz := hreach_of hr0 hz
    rcases (reaches_neg_one_iff z).mp hrz with ⟨m, hm⟩
    have hm0 : m % 3 = 0 := sameComp8_neg_one_mod3 hm (stepN_neg_b_pow 0) hz
    have hbm : step^[m + 1] (b * z) = -1 := by rw [stepN_b_mul, hm]
    have heq : m + 1 = 3 * (m / 3) + 1 := by omega
    rw [heq] at hbm
    exact sameComp_adj4_imp_adj8
      ((block_neg1_connected _ hbm (stepN_neg_b_pow _)).trans (neg_b_pow_sameComp4_1 (m / 3)))
  · intro z hz
    have hrz := hreach_of hr1 hz
    rcases (reaches_neg_one_iff z).mp hrz with ⟨m, hm⟩
    have hm1 : m % 3 = 1 := sameComp8_neg_one_mod3 hm stepN_neg_b hz
    have hbm : step^[m + 1] (b * z) = -1 := by rw [stepN_b_mul, hm]
    have heq : m + 1 = 3 * (m / 3) + 2 := by omega
    rw [heq] at hbm
    exact sameComp_adj4_imp_adj8
      ((block_neg1_connected _ hbm (stepN_neg_b_pow _)).trans (neg_b_pow_sameComp4_2 (m / 3)))
  · intro z hz
    have hrz := hreach_of hr2 hz
    rcases (reaches_neg_one_iff z).mp hrz with ⟨m, hm⟩
    have hm2 : m % 3 = 2 := sameComp8_neg_one_mod3 hm (stepN_neg_b_pow 2) hz
    have hbm : step^[m + 1] (b * z) = -1 := by rw [stepN_b_mul, hm]
    have heq : m + 1 = 3 * (m / 3 + 1) := by omega
    rw [heq] at hbm
    exact (sameComp_adj4_imp_adj8
      ((block_neg1_connected _ hbm (stepN_neg_b_pow _)).trans
        (neg_b_pow_sameComp4_0 (m / 3 + 1) (by omega)))).trans
      (sameComp_symm (fun _ _ => adj8_symm) sameComp8_neg_one_neg_b3)

/-! Section 6: Complex embedding, logarithmic spirals, and rotational order 8 -/

lemma toComplex_neg (z : GaussianInt) : toComplex (-z) = -toComplex z := by
  simp [toComplex]; ring

lemma toComplex_mul (z w : GaussianInt) : toComplex (z * w) = toComplex z * toComplex w := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  simp only [toComplex]
  change ((x * u + (-1) * y * v : ℤ) : ℂ) + ((x * v + y * u : ℤ) : ℂ) * Complex.I = _
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

lemma toComplex_pow (z : GaussianInt) (n : ℕ) : toComplex (z ^ n) = (toComplex z) ^ n := by
  induction n with
  | zero => simp [toComplex]
  | succ n ih => rw [pow_succ, pow_succ, toComplex_mul, ih]

lemma toComplex_b : toComplex b = -1 + Complex.I := by
  simp [toComplex, b]

lemma toComplex_b_polar :
    toComplex b =
      (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4)) := by
  rw [toComplex_b, ← Real.sqrt_eq_rpow]
  have hmul : Complex.I * (3 * Real.pi / 4 : ℂ) = (3 * Real.pi / 4 : ℝ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I]
  have hcos : Complex.cos (3 * Real.pi / 4 : ℝ) = -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos]
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four, Complex.ofReal_neg]
  have hsin : Complex.sin (3 * Real.pi / 4 : ℝ) = (Real.sqrt 2 / 2 : ℝ) := by
    rw [← Complex.ofReal_sin]
    congr 1
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [hcos, hsin]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  push_cast
  linear_combination (1 / 2 - Complex.I / 2) * hsq

lemma toComplex_b_cube_polar :
    (toComplex b) ^ 3 =
      (((2 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) := by
  have hb3 : (toComplex b) ^ 3 = 2 + 2 * Complex.I := by
    rw [toComplex_b]
    ring_nf
    rw [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  rw [hb3]
  have hrpow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hmul : Complex.I * (Real.pi / 4 : ℂ) = (Real.pi / 4 : ℝ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I]
  have hcos : Complex.cos (Real.pi / 4 : ℝ) = (Real.sqrt 2 / 2 : ℝ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin (Real.pi / 4 : ℝ) = (Real.sqrt 2 / 2 : ℝ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos, hsin]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  push_cast
  linear_combination -(1 + Complex.I) * hsq

lemma toComplex_neg_b_pow_mem_spiral (r : Fin 3) (k : ℕ) :
    toComplex (-(b ^ (3 * k + (r : ℕ)))) ∈ spiral r := by
  refine ⟨(k : ℝ), ?_⟩
  rw [rpow_eq_pow, toComplex_neg, toComplex_pow, pow_add, pow_mul, toComplex_b_cube_polar, mul_pow]
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Complex.exp_nat_mul]
  have h1 : (3 / 2 : ℝ) * (k : ℝ) = 3 * (k : ℝ) / 2 := by ring
  have h2 : (k : ℂ) * (Complex.I * ((Real.pi : ℂ) / 4)) =
      Complex.I * ((Real.pi : ℂ) * (k : ℝ) / 4) := by push_cast; ring
  rw [h1, h2]
  ring

lemma omega_props_and_spirals :
    let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
    ω ^ 3 = 1 ∧ ω ≠ 1 ∧
    (fun c => ω * c) '' spiral 0 = spiral 1 ∧
    (fun c => ω * c) '' spiral 1 = spiral 2 ∧
    (fun c => ω * c) '' spiral 2 = spiral 0 := by
  intro ω
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (Complex.I * (2 * Real.pi / 3)) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hωne : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp [ω] at hre
    have harg : Complex.I * (2 * Real.pi / 3 : ℂ) = (2 * Real.pi / 3 : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [hcos] at hre
    norm_num at hre
  -- Fundamental algebraic identity: ω = toComplex b * 2^(-1/2) * exp(-I * pi / 12)
  have hstep_id : ∀ t : ℝ,
      ω * (((Real.rpow 2 (3 * t / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (t : ℂ) / 4))) =
      toComplex b *
        (((Real.rpow 2 (3 * (t - 1 / 3) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi * ((t - 1 / 3 : ℝ) : ℂ) / 4))) := by
    intro t
    simp only [rpow_eq_pow]
    rw [toComplex_b_polar]
    have hr : (2 : ℝ) ^ (3 * t / 2) = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 * (t - 1 / 3) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have he : Complex.exp (Complex.I * (2 * Real.pi / 3)) *
        Complex.exp (Complex.I * (Real.pi * (t : ℂ) / 4)) =
        Complex.exp (Complex.I * (3 * Real.pi / 4)) *
        Complex.exp (Complex.I * (Real.pi * ((t - 1 / 3 : ℝ) : ℂ) / 4)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp [ω]
    rw [hr, Complex.ofReal_mul]
    calc Complex.exp (Complex.I * (2 * ↑Real.pi / 3)) *
          ((↑((2 : ℝ) ^ (1 / 2 : ℝ)) * ↑((2 : ℝ) ^ (3 * (t - 1 / 3) / 2))) *
            Complex.exp (Complex.I * (↑Real.pi * ↑t / 4)))
        = (↑((2 : ℝ) ^ (1 / 2 : ℝ)) * ↑((2 : ℝ) ^ (3 * (t - 1 / 3) / 2))) *
          (Complex.exp (Complex.I * (2 * ↑Real.pi / 3)) *
            Complex.exp (Complex.I * (↑Real.pi * ↑t / 4))) := by ring
      _ = (↑((2 : ℝ) ^ (1 / 2 : ℝ)) * ↑((2 : ℝ) ^ (3 * (t - 1 / 3) / 2))) *
          (Complex.exp (Complex.I * (3 * ↑Real.pi / 4)) *
            Complex.exp (Complex.I * (↑Real.pi * ↑(t - 1 / 3) / 4))) := by rw [he]
      _ = _ := by ring
  -- Also the wrap-around identity: ω * (toComplex b)^2 = 2 * exp(I * pi / 6)
  have hwrap_id : ∀ t : ℝ,
      ω * ((toComplex b) ^ 2 *
        (((Real.rpow 2 (3 * t / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (t : ℂ) / 4)))) =
      ((Real.rpow 2 (3 * (t + 2 / 3) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * ((t + 2 / 3 : ℝ) : ℂ) / 4)) := by
    intro t
    simp only [rpow_eq_pow]
    have hb2 : (toComplex b) ^ 2 = (2 : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 2)) := by
      have h1 : (toComplex b) ^ 2 = -2 * Complex.I := by
        rw [toComplex_b]; ring_nf; rw [Complex.I_sq]; ring
      rw [h1]
      have harg : Complex.I * (3 * Real.pi / 2 : ℂ) = (3 * Real.pi / 2 : ℝ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      have hcos : Complex.cos (3 * Real.pi / 2 : ℝ) = 0 := by
        rw [← Complex.ofReal_cos]
        have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_two]; simp
      have hsin : Complex.sin (3 * Real.pi / 2 : ℝ) = -1 := by
        rw [← Complex.ofReal_sin]
        have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.sin_add_pi, Real.sin_pi_div_two]; simp
      rw [hcos, hsin]; ring
    rw [hb2]
    have hr : (2 : ℝ) ^ (3 * (t + 2 / 3) / 2) = 2 * (2 : ℝ) ^ (3 * t / 2) := by
      have : 3 * (t + 2 / 3) / 2 = 1 + 3 * t / 2 := by ring
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have he : Complex.exp (Complex.I * (2 * Real.pi / 3)) *
        Complex.exp (Complex.I * (3 * Real.pi / 2)) *
        Complex.exp (Complex.I * (Real.pi * (t : ℂ) / 4)) =
        Complex.exp (Complex.I * (Real.pi * ((t + 2 / 3 : ℝ) : ℂ) / 4)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hdiff : Complex.I * (2 * Real.pi / 3 : ℂ) + Complex.I * (3 * Real.pi / 2 : ℂ) +
          Complex.I * (Real.pi * (t : ℂ) / 4) =
          Complex.I * (Real.pi * ((t + 2 / 3 : ℝ) : ℂ) / 4) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp [ω]
    rw [hr, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc Complex.exp (Complex.I * (2 * ↑Real.pi / 3)) *
          (2 * Complex.exp (Complex.I * (3 * ↑Real.pi / 2)) *
            (↑((2 : ℝ) ^ (3 * t / 2)) * Complex.exp (Complex.I * (↑Real.pi * ↑t / 4))))
        = 2 * ↑((2 : ℝ) ^ (3 * t / 2)) *
          (Complex.exp (Complex.I * (2 * ↑Real.pi / 3)) *
            Complex.exp (Complex.I * (3 * ↑Real.pi / 2)) *
            Complex.exp (Complex.I * (↑Real.pi * ↑t / 4))) := by ring
      _ = 2 * ↑((2 : ℝ) ^ (3 * t / 2)) *
          Complex.exp (Complex.I * (↑Real.pi * ((t + 2 / 3 : ℝ) : ℂ) / 4)) := by rw [he]
  refine ⟨hω3, hωne, ?_, ?_, ?_⟩
  · ext c
    simp only [Set.mem_image, spiral, Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    constructor
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      refine ⟨t - 1 / 3, ?_⟩
      have h := hstep_id t
      linear_combination -h
    · rintro ⟨s, rfl⟩
      refine ⟨-1 * ((Real.rpow 2 (3 * (s + 1 / 3) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * ((s + 1 / 3 : ℝ) : ℂ) / 4)), ⟨s + 1 / 3, rfl⟩, ?_⟩
      have h := hstep_id (s + 1 / 3)
      have hsimp : (s + 1 / 3 : ℝ) - 1 / 3 = s := by ring
      rw [hsimp] at h
      linear_combination -h
  · ext c
    simp only [Set.mem_image, spiral, Set.mem_ofPred_eq, Fin.val_one, Fin.val_two, pow_one]
    constructor
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      refine ⟨t - 1 / 3, ?_⟩
      have h := hstep_id t
      linear_combination -(toComplex b) * h
    · rintro ⟨s, rfl⟩
      refine ⟨-toComplex b * ((Real.rpow 2 (3 * (s + 1 / 3) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * ((s + 1 / 3 : ℝ) : ℂ) / 4)), ⟨s + 1 / 3, rfl⟩, ?_⟩
      have h := hstep_id (s + 1 / 3)
      have hsimp : (s + 1 / 3 : ℝ) - 1 / 3 = s := by ring
      rw [hsimp] at h
      linear_combination -(toComplex b) * h
  · ext c
    simp only [Set.mem_image, spiral, Set.mem_ofPred_eq, Fin.val_two, Fin.val_zero, pow_zero]
    constructor
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      refine ⟨t + 2 / 3, ?_⟩
      have h := hwrap_id t
      linear_combination -h
    · rintro ⟨s, rfl⟩
      refine ⟨-(toComplex b) ^ 2 * ((Real.rpow 2 (3 * (s - 2 / 3) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * ((s - 2 / 3 : ℝ) : ℂ) / 4)), ⟨s - 2 / 3, rfl⟩, ?_⟩
      have h := hwrap_id (s - 2 / 3)
      have hsimp : (s - 2 / 3 : ℝ) + 2 / 3 = s := by ring
      rw [hsimp] at h
      linear_combination -h

lemma b_pow_pos_real_iff (n : ℕ) :
    (∃ r : ℝ, 0 < r ∧ (toComplex b) ^ n = (r : ℂ)) ↔ 8 ∣ n := by
  have hb8 : (toComplex b) ^ 8 = (16 : ℂ) := by
    rw [toComplex_b]
    have h2 : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
    have h4 : (-1 + Complex.I) ^ 4 = -4 := by
      calc (-1 + Complex.I) ^ 4 = ((-1 + Complex.I) ^ 2) ^ 2 := by ring
        _ = (-2 * Complex.I) ^ 2 := by rw [h2]
        _ = -4 := by ring_nf; rw [Complex.I_sq]; ring
    calc (-1 + Complex.I) ^ 8 = ((-1 + Complex.I) ^ 4) ^ 2 := by ring
      _ = (-4 : ℂ) ^ 2 := by rw [h4]
      _ = 16 := by norm_num
  constructor
  · rintro ⟨r, hrpos, hr⟩
    have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
    rw [hdiv, pow_add, pow_mul, hb8] at hr
    have hpos : (0 : ℝ) < (16 : ℝ) ^ (n / 8) := by positivity
    have hrem : n % 8 < 8 := Nat.mod_lt n (by norm_num)
    suffices h0 : n % 8 = 0 from Nat.dvd_of_mod_eq_zero h0
    have h16 : (16 : ℂ) ^ (n / 8) = (((16 : ℝ) ^ (n / 8) : ℝ) : ℂ) := by push_cast; rfl
    rw [h16] at hr
    have hmod_ne : ∀ {x y : ℝ}, (toComplex b) ^ (n % 8) = (x : ℂ) + (y : ℂ) * Complex.I →
        (y ≠ 0 ∨ x ≤ 0) → False := by
      intro x y hxy hbad
      rw [hxy] at hr
      have him := congrArg Complex.im hr
      have hre := congrArg Complex.re hr
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        mul_one, zero_add, add_zero, sub_zero] at him hre
      rcases hbad with hy | hx
      · have : y = 0 := by nlinarith
        exact hy this
      · nlinarith
    interval_cases h : n % 8
    · rfl
    · exfalso; apply hmod_ne (x := -1) (y := 1)
      · rw [pow_one, toComplex_b]; push_cast; ring
      · left; norm_num
    · exfalso; apply hmod_ne (x := 0) (y := -2)
      · rw [toComplex_b]; ring_nf; rw [Complex.I_sq]; push_cast; ring
      · left; norm_num
    · exfalso; apply hmod_ne (x := 2) (y := 2)
      · rw [toComplex_b]
        have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        ring_nf; rw [Complex.I_sq, h3]; push_cast; ring
      · left; norm_num
    · exfalso; apply hmod_ne (x := -4) (y := 0)
      · rw [toComplex_b]
        have h2 : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
        calc (-1 + Complex.I) ^ 4 = ((-1 + Complex.I) ^ 2) ^ 2 := by ring
          _ = (-2 * Complex.I) ^ 2 := by rw [h2]
          _ = (-4 : ℝ) + (0 : ℝ) * Complex.I := by ring_nf; rw [Complex.I_sq]; push_cast; ring
      · right; norm_num
    · exfalso; apply hmod_ne (x := 4) (y := -4)
      · rw [toComplex_b]
        have h4 : (-1 + Complex.I) ^ 4 = -4 := by
          have h2 : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
          calc (-1 + Complex.I) ^ 4 = ((-1 + Complex.I) ^ 2) ^ 2 := by ring
            _ = (-2 * Complex.I) ^ 2 := by rw [h2]
            _ = -4 := by ring_nf; rw [Complex.I_sq]; ring
        calc (-1 + Complex.I) ^ 5 = (-1 + Complex.I) ^ 4 * (-1 + Complex.I) := by ring
          _ = -4 * (-1 + Complex.I) := by rw [h4]
          _ = (4 : ℝ) + (-4 : ℝ) * Complex.I := by push_cast; ring
      · left; norm_num
    · exfalso; apply hmod_ne (x := 0) (y := 8)
      · rw [toComplex_b]
        have h2 : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
        calc (-1 + Complex.I) ^ 6 = ((-1 + Complex.I) ^ 2) ^ 3 := by ring
          _ = (-2 * Complex.I) ^ 3 := by rw [h2]
          _ = (0 : ℝ) + (8 : ℝ) * Complex.I := by
            have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
            ring_nf; rw [h3]; push_cast; ring
      · left; norm_num
    · exfalso; apply hmod_ne (x := -8) (y := -8)
      · rw [toComplex_b]
        have h6 : (-1 + Complex.I) ^ 6 = 8 * Complex.I := by
          have h2 : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
          have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
          calc (-1 + Complex.I) ^ 6 = ((-1 + Complex.I) ^ 2) ^ 3 := by ring
            _ = (-2 * Complex.I) ^ 3 := by rw [h2]
            _ = 8 * Complex.I := by ring_nf; rw [h3]; ring
        calc (-1 + Complex.I) ^ 7 = (-1 + Complex.I) ^ 6 * (-1 + Complex.I) := by ring
          _ = 8 * Complex.I * (-1 + Complex.I) := by rw [h6]
          _ = (-8 : ℝ) + (-8 : ℝ) * Complex.I := by
            ring_nf; rw [Complex.I_sq]; push_cast; ring
      · left; norm_num
  · rintro ⟨q, rfl⟩
    refine ⟨(16 : ℝ) ^ q, by positivity, ?_⟩
    rw [pow_mul, hb8]
    push_cast
    rfl

end OMA.P_mo_434028_c3

open OMA.P_mo_434028_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_434028_c3.main := by
  refine ⟨spec, unit_of, fun z hz => ?_, reaches_b_iff, finite_comps_three_colors, ?_, ?_, ?_,
    b_pow_pos_real_iff⟩
  · obtain ⟨u, hu⟩ := exists_reach _ z rfl hz
    exact ⟨u, hu, fun v hv => uniq z v u hv hu⟩
  · -- Feature 2 & 3a under Adj4
    dsimp only
    have hr3 : Reaches (-(b ^ 3)) (-1) := (reaches_neg_one_iff _).mpr ⟨3, stepN_neg_b_pow 3⟩
    have hr1 : Reaches (-b) (-1) := (reaches_neg_one_iff _).mpr ⟨1, stepN_neg_b⟩
    have hr2 : Reaches (-(b ^ 2)) (-1) := (reaches_neg_one_iff _).mpr ⟨2, stepN_neg_b_pow 2⟩
    refine ⟨hr3, hr1, hr2, infinite_comp4_neg1.1, infinite_comp4_neg1.2.1, infinite_comp4_neg1.2.2,
      ?_, ?_, ?_, comp4_neg_one_singleton, neg_one_classify_adj4,
      b_mul_cycle_adj4.1, b_mul_cycle_adj4.2.1, b_mul_cycle_adj4.2.2⟩
    · intro h
      have := sameComp8_neg_one_mod3 (stepN_neg_b_pow 3) stepN_neg_b
        (sameComp_adj4_imp_adj8 h)
      omega
    · intro h
      have := sameComp8_neg_one_mod3 stepN_neg_b (stepN_neg_b_pow 2)
        (sameComp_adj4_imp_adj8 h)
      omega
    · intro h
      have := sameComp8_neg_one_mod3 (stepN_neg_b_pow 2) (stepN_neg_b_pow 3)
        (sameComp_adj4_imp_adj8 h)
      omega
  · -- Feature 2 & 3a under Adj8
    dsimp only
    have hr0 : Reaches (-1) (-1) := reaches_of_eval 10 (-1) (-1) (by decide)
    have hr1 : Reaches (-b) (-1) := (reaches_neg_one_iff _).mpr ⟨1, stepN_neg_b⟩
    have hr2 : Reaches (-(b ^ 2)) (-1) := (reaches_neg_one_iff _).mpr ⟨2, stepN_neg_b_pow 2⟩
    have hinf0 : (CompOf Adj8 (-1) (-1)).Infinite := by
      refine infinite_comp4_neg1.1.mono (fun w hw => ?_)
      exact sameComp8_neg_one_neg_b3.trans (sameComp_adj4_imp_adj8 hw)
    have hinf1 : (CompOf Adj8 (-1) (-b)).Infinite :=
      infinite_comp4_neg1.2.1.mono (fun _ hw => sameComp_adj4_imp_adj8 hw)
    have hinf2 : (CompOf Adj8 (-1) (-(b ^ 2))).Infinite :=
      infinite_comp4_neg1.2.2.mono (fun _ hw => sameComp_adj4_imp_adj8 hw)
    refine ⟨hr0, hr1, hr2, hinf0, hinf1, hinf2, ?_, ?_, ?_, neg_one_classify_adj8,
      b_mul_cycle_adj8.1, b_mul_cycle_adj8.2.1, b_mul_cycle_adj8.2.2⟩
    · intro h
      have := sameComp8_neg_one_mod3 (stepN_neg_b_pow 0) stepN_neg_b h
      omega
    · intro h
      have := sameComp8_neg_one_mod3 stepN_neg_b (stepN_neg_b_pow 2) h
      omega
    · intro h
      have := sameComp8_neg_one_mod3 (stepN_neg_b_pow 2) (stepN_neg_b_pow 0) h
      omega
  · -- Feature 3b: logarithmic spirals and exact 2pi/3 rotation
    refine ⟨fun k hk => ?_, omega_props_and_spirals⟩
    refine ⟨neg_b_pow_sameComp4_0 k hk, neg_b_pow_sameComp4_1 k, neg_b_pow_sameComp4_2 k,
      ?_, ?_, ?_⟩
    · simpa using toComplex_neg_b_pow_mem_spiral 0 k
    · simpa using toComplex_neg_b_pow_mem_spiral 1 k
    · simpa using toComplex_neg_b_pow_mem_spiral 2 k
