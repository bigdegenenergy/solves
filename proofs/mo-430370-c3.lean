import OMAStatements.S_mo_430370_c3
import Mathlib

/-!
Proof of `OMA.S_mo_430370_c3.main`: full anisotropic Calderon-Zygmund decomposition on `R^d x R`
with exact `(r, r^p)` cylinders and bounded overlap for every `d >= 1` and every `p > 0`.

Method:
1. Define exact open cylinders `cylSet p z r = (z.1 - r, z.1 + r)^d x (z.2 - r^p / 2, z.2 + r^p / 2)`
   and the associated anisotropic quasi-distance `rho p z w = max (dist z.1 w.1) ((2 * |z.2 - w.2|)^p⁻¹)`
   with quasi-triangle constant `K p = 2^p⁻¹`.
2. Define the open superlevel set `Omega` where some centered exact cylinder has `|f|`-average `> alpha`.
   Prove the weak-type `(1, 1)` volume bound on `Omega` via finite Vitali selection on compact subsets
   and inner regularity of Lebesgue measure.
3. Prove `|f z| <= C_diff * alpha` a.e. outside `Omega` using a nested anisotropic dyadic `VitaliFamily`
   (the dyadic differentiation grid structure from `mo-430370`).
4. Construct an anisotropic Whitney covering of `Omega` by exact cylinders `Q_i` via a maximal pairwise
   disjoint family of small cylinders `cylSet p z (eps * d_rho(z, Omega^c))`, proving exact covering,
   bounded overlap `<= N_ov`, uniform average upper bounds, and the measure sum bound.
5. Disjointify `Omega = bigcup E_i` with `E_i <= Q_i` using a countable enumeration, define
   `b_i = 1_{E_i} f - (|Q_i|⁻¹ int_{E_i} f) 1_{Q_i}` and `g = 1_{Omega^c} f + sum' (|Q_i|⁻¹ int_{E_i} f) 1_{Q_i}`,
   and verify all pointwise, `L^inf`, `L^1`, cancellation, and summability estimates.
-/

open MeasureTheory Set Filter Metric

namespace OMA.P_mo_430370_c3

open OMA.S_mo_430370_c3

/-! Part 1: Exact cylinders and anisotropic quasi-distance -/

/-- Exact open cylinder centered at `z` with spatial radius `r` and time height `r^p`. -/
def cylSet {d : ℕ} (p : ℝ) (z : SpaceTime d) (r : ℝ) : Set (SpaceTime d) :=
  (Set.pi Set.univ (fun j : Fin d => Ioo (z.1 j - r) (z.1 j + r))) ×ˢ
    Ioo (z.2 - r ^ p / 2) (z.2 + r ^ p / 2)

/-- Build an `ExactCylinder` from center `z` and positive radius `r`. -/
def mkCyl {d : ℕ} (z : SpaceTime d) (r : ℝ) (hr : 0 < r) : ExactCylinder d where
  x0 := z.1
  t0 := z.2
  r := r
  r_pos := hr

theorem mkCyl_toSet {d : ℕ} (p : ℝ) (z : SpaceTime d) (r : ℝ) (hr : 0 < r) :
    (mkCyl z r hr).toSet p = cylSet p z r := rfl

/-- Anisotropic quasi-distance corresponding to `cylSet`. -/
noncomputable def rho {d : ℕ} (p : ℝ) (z w : SpaceTime d) : ℝ :=
  max (dist z.1 w.1) ((2 * |z.2 - w.2|) ^ p⁻¹)

/-- Quasi-triangle constant `K(p) = 2^(1/p) > 1`. -/
noncomputable def K (p : ℝ) : ℝ := (2 : ℝ) ^ p⁻¹

/-- Vitali enlargement factor `Lambda(p) = max 3 (3^(1/p))`. -/
noncomputable def Lam (p : ℝ) : ℝ := max 3 ((3 : ℝ) ^ p⁻¹)

theorem one_lt_K {p : ℝ} (hp : 0 < p) : 1 < K p :=
  Real.one_lt_rpow (by norm_num) (inv_pos.2 hp)

theorem K_pos {p : ℝ} (hp : 0 < p) : 0 < K p :=
  lt_trans zero_lt_one (one_lt_K hp)

theorem three_le_Lam (p : ℝ) : (3 : ℝ) ≤ Lam p := le_max_left _ _

theorem Lam_pos (p : ℝ) : 0 < Lam p := lt_of_lt_of_le (by norm_num) (three_le_Lam p)

theorem three_le_Lam_rpow {p : ℝ} (hp : 0 < p) : (3 : ℝ) ≤ (Lam p) ^ p := by
  have h1 : (3 : ℝ) ^ p⁻¹ ≤ Lam p := le_max_right _ _
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hp.le
  rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 3) hp.ne'] at h2

theorem rho_nonneg {d : ℕ} (p : ℝ) (z w : SpaceTime d) : 0 ≤ rho p z w :=
  le_max_of_le_left dist_nonneg

theorem rho_self {d : ℕ} {p : ℝ} (hp : 0 < p) (z : SpaceTime d) : rho p z z = 0 := by
  simp [rho, Real.zero_rpow (inv_ne_zero hp.ne')]

theorem rho_symm {d : ℕ} (p : ℝ) (z w : SpaceTime d) : rho p z w = rho p w z := by
  simp only [rho, dist_comm, abs_sub_comm]

theorem rpow_add_le {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p⁻¹ ≤ K p * (a ^ p⁻¹ + b ^ p⁻¹) := by
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb) h1 (inv_nonneg.2 hp.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm] at h2
  have h3 : (max a b) ^ p⁻¹ ≤ a ^ p⁻¹ + b ^ p⁻¹ := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p⁻¹]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p⁻¹]
  calc (a + b) ^ p⁻¹ ≤ (2 : ℝ) ^ p⁻¹ * (max a b) ^ p⁻¹ := h2
    _ ≤ K p * (a ^ p⁻¹ + b ^ p⁻¹) := by
        unfold K; exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)

theorem rho_triangle {d : ℕ} {p : ℝ} (hp : 0 < p) (z u w : SpaceTime d) :
    rho p z w ≤ K p * (rho p z u + rho p u w) := by
  have hK : 1 ≤ K p := (one_lt_K hp).le
  apply max_le
  · have h1 : dist z.1 w.1 ≤ dist z.1 u.1 + dist u.1 w.1 := dist_triangle _ _ _
    have h2 : dist z.1 u.1 + dist u.1 w.1 ≤ rho p z u + rho p u w :=
      add_le_add (le_max_left _ _) (le_max_left _ _)
    nlinarith [rho_nonneg p z u, rho_nonneg p u w]
  · have h1 : 2 * |z.2 - w.2| ≤ 2 * |z.2 - u.2| + 2 * |u.2 - w.2| := by
      have := abs_sub_le z.2 u.2 w.2; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hp.le)
    have h3 := rpow_add_le hp (a := 2 * |z.2 - u.2|) (b := 2 * |u.2 - w.2|) (by positivity) (by positivity)
    have h4 : (2 * |z.2 - u.2|) ^ p⁻¹ + (2 * |u.2 - w.2|) ^ p⁻¹ ≤ rho p z u + rho p u w :=
      add_le_add (le_max_right _ _) (le_max_right _ _)
    calc (2 * |z.2 - w.2|) ^ p⁻¹ ≤ (2 * |z.2 - u.2| + 2 * |u.2 - w.2|) ^ p⁻¹ := h2
      _ ≤ K p * ((2 * |z.2 - u.2|) ^ p⁻¹ + (2 * |u.2 - w.2|) ^ p⁻¹) := h3
      _ ≤ K p * (rho p z u + rho p u w) := mul_le_mul_of_nonneg_left h4 (K_pos hp).le

theorem mem_cylSet_iff {d : ℕ} {p : ℝ} (hp : 0 < p) (z w : SpaceTime d) {r : ℝ} (hr : 0 < r) :
    w ∈ cylSet p z r ↔ rho p z w < r := by
  simp only [cylSet, mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ioo, rho, max_lt_iff]
  constructor
  · rintro ⟨hx, ht1, ht2⟩
    refine ⟨(dist_pi_lt_iff hr).2 fun j => ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      have := hx j; constructor <;> linarith
    · have ht : 2 * |z.2 - w.2| < r ^ p := by
        have habs : |z.2 - w.2| < r ^ p / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      have hlt := Real.rpow_lt_rpow (by positivity) ht (inv_pos.2 hp)
      rwa [Real.rpow_rpow_inv hr.le hp.ne'] at hlt
  · rintro ⟨hx, ht⟩
    rw [dist_pi_lt_iff hr] at hx
    refine ⟨fun j => ?_, ?_⟩
    · have hj := hx j
      rw [Real.dist_eq, abs_lt] at hj
      constructor <;> linarith
    · have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) ht hp
      rw [Real.rpow_inv_rpow (by positivity) hp.ne'] at hlt
      have habs : |z.2 - w.2| < r ^ p / 2 := by linarith
      rw [abs_lt] at habs
      constructor <;> linarith

theorem isOpen_cylSet {d : ℕ} (p : ℝ) (z : SpaceTime d) (r : ℝ) : IsOpen (cylSet p z r) :=
  (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo

theorem measurableSet_cylSet {d : ℕ} (p : ℝ) (z : SpaceTime d) (r : ℝ) :
    MeasurableSet (cylSet p z r) :=
  (isOpen_cylSet p z r).measurableSet

theorem self_mem_cylSet {d : ℕ} {p : ℝ} (hp : 0 < p) (z : SpaceTime d) {r : ℝ} (hr : 0 < r) :
    z ∈ cylSet p z r := by
  rw [mem_cylSet_iff hp z z hr, rho_self hp]; exact hr

theorem cylSet_mono {d : ℕ} {p : ℝ} (hp : 0 < p) (z : SpaceTime d) {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hle : r1 ≤ r2) : cylSet p z r1 ⊆ cylSet p z r2 := by
  intro w hw
  rw [mem_cylSet_iff hp z w (lt_of_lt_of_le hr1 hle)]
  rw [mem_cylSet_iff hp z w hr1] at hw
  exact lt_of_lt_of_le hw hle

theorem volume_cylSet {d : ℕ} (p : ℝ) (z : SpaceTime d) {r : ℝ} (hr : 0 < r) :
    volume (cylSet p z r) = ENNReal.ofReal ((2 : ℝ) ^ d * r ^ ((d : ℝ) + p)) := by
  rw [cylSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ioo, Real.volume_Ioo]
  have h1 : ∀ j : Fin d, z.1 j + r - (z.1 j - r) = 2 * r := fun _ => by ring
  have h2 : z.2 + r ^ p / 2 - (z.2 - r ^ p / 2) = r ^ p := by ring
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, Real.rpow_add hr, Real.rpow_natCast]
  ring

theorem volume_real_cylSet {d : ℕ} (p : ℝ) (z : SpaceTime d) {r : ℝ} (hr : 0 < r) :
    volume.real (cylSet p z r) = (2 : ℝ) ^ d * r ^ ((d : ℝ) + p) := by
  rw [measureReal_def, volume_cylSet p z hr, ENNReal.toReal_ofReal (by positivity)]

theorem volume_real_cylSet_pos {d : ℕ} (p : ℝ) (z : SpaceTime d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (cylSet p z r) := by
  rw [volume_real_cylSet p z hr]; positivity

theorem volume_cylSet_ne_top {d : ℕ} (p : ℝ) (z : SpaceTime d) {r : ℝ} (hr : 0 < r) :
    volume (cylSet p z r) ≠ ⊤ := by
  rw [volume_cylSet p z hr]; exact ENNReal.ofReal_ne_top

theorem volume_real_cylSet_scale {d : ℕ} (p : ℝ) (z w : SpaceTime d) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) :
    volume.real (cylSet p z (c * r)) = c ^ ((d : ℝ) + p) * volume.real (cylSet p w r) := by
  rw [volume_real_cylSet p z (mul_pos hc hr), volume_real_cylSet p w hr,
    Real.mul_rpow hc.le hr.le]
  ring

theorem volume_cylSet_scale {d : ℕ} (p : ℝ) (z w : SpaceTime d) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) :
    volume (cylSet p z (c * r)) = ENNReal.ofReal (c ^ ((d : ℝ) + p)) * volume (cylSet p w r) := by
  rw [volume_cylSet p z (mul_pos hc hr), volume_cylSet p w hr,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hc.le hr.le]
  congr 1; ring

theorem cylSet_vitali_enlarge {d : ℕ} {p : ℝ} (hp : 0 < p) {z1 z2 : SpaceTime d} {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hle : r2 ≤ r1)
    (hne : (cylSet p z1 r1 ∩ cylSet p z2 r2).Nonempty) :
    cylSet p z2 r2 ⊆ cylSet p z1 (Lam p * r1) := by
  obtain ⟨u, hu1, hu2⟩ := hne
  intro w hw
  rw [mem_cylSet_iff hp z1 u hr1] at hu1
  rw [mem_cylSet_iff hp z2 u hr2] at hu2
  rw [mem_cylSet_iff hp z2 w hr2] at hw
  rw [mem_cylSet_iff hp z1 w (mul_pos (Lam_pos p) hr1)]
  simp only [rho, max_lt_iff] at hu1 hu2 hw ⊢
  constructor
  · have h1 : dist z1.1 w.1 ≤ dist z1.1 u.1 + dist u.1 z2.1 + dist z2.1 w.1 :=
      le_trans (dist_triangle z1.1 z2.1 w.1) (add_le_add (dist_triangle z1.1 u.1 z2.1) le_rfl)
    rw [dist_comm u.1 z2.1] at h1
    have hL := three_le_Lam p
    nlinarith
  · have lift : ∀ a b : ℝ, (2 * |a - b|) ^ p⁻¹ < r1 → 2 * |a - b| < r1 ^ p := by
      intro a b h
      have h' := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h hp
      rwa [Real.rpow_inv_rpow (by positivity) hp.ne'] at h'
    have h1 := lift z1.2 u.2 hu1.2
    have h2 := lift z2.2 u.2 (lt_of_lt_of_le hu2.2 hle)
    have h3 := lift z2.2 w.2 (lt_of_lt_of_le hw.2 hle)
    have htri : |z1.2 - w.2| ≤ |z1.2 - u.2| + |z2.2 - u.2| + |z2.2 - w.2| := by
      have ha := abs_sub_le z1.2 u.2 w.2
      have hb := abs_sub_le u.2 z2.2 w.2
      rw [abs_sub_comm u.2 z2.2] at hb
      linarith
    have hsum : 2 * |z1.2 - w.2| < (Lam p * r1) ^ p := by
      rw [Real.mul_rpow (Lam_pos p).le hr1.le]
      have hLp := three_le_Lam_rpow hp
      have hrp : 0 < r1 ^ p := Real.rpow_pos_of_pos hr1 p
      nlinarith
    have hlt := Real.rpow_lt_rpow (by positivity) hsum (inv_pos.2 hp)
    rwa [Real.rpow_rpow_inv (mul_pos (Lam_pos p) hr1).le hp.ne'] at hlt

/-! Part 2: Superlevel set `Omega`, finite Vitali lemma, and weak-type `(1, 1)` bound -/

/-- Superlevel set where some centered exact cylinder has `|f|`-average strictly exceeding `alpha`. -/
def Omega {d : ℕ} (p α : ℝ) (f : SpaceTime d → ℝ) : Set (SpaceTime d) :=
  {z | ∃ r : ℝ, 0 < r ∧ α * volume.real (cylSet p z r) < ∫ w in cylSet p z r, |f w|}

theorem isOpen_Omega {d : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) : IsOpen (Omega p α f) := by
  rw [isOpen_iff_forall_mem_open]
  intro z ⟨r, hr, hlt⟩
  set I := ∫ w in cylSet p z r, |f w| with hI
  set V := volume.real (cylSet p z r) with hV
  have hVpos : 0 < V := volume_real_cylSet_pos p z hr
  have hdp : 0 < (d : ℝ) + p := by positivity
  have hrat : 1 < I / (α * V) := (one_lt_div (mul_pos hα hVpos)).2 hlt
  set m := (1 + I / (α * V)) / 2 with hm
  have hm1 : 1 < m := by linarith
  have hm2 : m < I / (α * V) := by linarith
  set θ := m ^ ((d : ℝ) + p)⁻¹ with hθ
  have hθ1 : 1 < θ := Real.one_lt_rpow hm1 (inv_pos.2 hdp)
  have hθpow : θ ^ ((d : ℝ) + p) = m := Real.rpow_inv_rpow (by linarith) hdp.ne'
  set r' := θ * r with hr'
  have hr_lt : r < r' := by nlinarith
  have hr'pos : 0 < r' := lt_trans hr hr_lt
  set δx := r' - r with hδx
  have hδx_pos : 0 < δx := sub_pos.2 hr_lt
  have hrp_lt : r ^ p < r' ^ p := Real.rpow_lt_rpow hr.le hr_lt hp
  set δt := (r' ^ p - r ^ p) / 2 with hδt
  have hδt_pos : 0 < δt := by linarith
  let U : Set (SpaceTime d) :=
    (Set.pi Set.univ (fun j : Fin d => Ioo (z.1 j - δx) (z.1 j + δx))) ×ˢ
      Ioo (z.2 - δt) (z.2 + δt)
  refine ⟨U, ?_, (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo, ?_⟩
  · intro z' hz'
    refine ⟨r', hr'pos, ?_⟩
    have hsub : cylSet p z r ⊆ cylSet p z' r' := by
      intro w hw
      simp only [U, cylSet, mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ioo] at hz' hw ⊢
      refine ⟨fun j => ?_, ?_, ?_⟩
      · have h1 := hz'.1 j; have h2 := hw.1 j
        constructor <;> linarith
      · linarith [hz'.2.1, hz'.2.2, hw.2.1, hw.2.2]
      · linarith [hz'.2.1, hz'.2.2, hw.2.1, hw.2.2]
    have hint : I ≤ ∫ w in cylSet p z' r', |f w| :=
      setIntegral_mono_set hf.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
        hsub.eventuallyLE
    have hvol : volume.real (cylSet p z' r') = m * V := by
      rw [hr', volume_real_cylSet_scale p z' z (lt_trans zero_lt_one hθ1) hr, hθpow]
    have hlt' : α * (m * V) < I := by
      have := (lt_div_iff₀ (mul_pos hα hVpos)).1 hm2
      linarith
    rw [hvol]
    linarith
  · simp only [U, mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
    exact ⟨fun _ => ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem finite_vitali_aux {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∀ (n : ℕ) (F : Finset (SpaceTime d × ℝ)), F.card ≤ n → (∀ a ∈ F, 0 < a.2) →
      ∃ G : Finset (SpaceTime d × ℝ), G ⊆ F ∧
        (G : Set (SpaceTime d × ℝ)).PairwiseDisjoint (fun a => cylSet p a.1 a.2) ∧
        ∀ a ∈ F, ∃ b ∈ G, cylSet p a.1 a.2 ⊆ cylSet p b.1 (Lam p * b.2) := by
  classical
  intro n
  induction n with
  | zero =>
    intro F hcard _
    have hF : F = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hF
    exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | succ n ih =>
    intro F hcard hpos
    by_cases hne : F.Nonempty
    · obtain ⟨b, hbF, hbmax⟩ := F.exists_max_image Prod.snd hne
      let F' := F.filter (fun a => Disjoint (cylSet p a.1 a.2) (cylSet p b.1 b.2))
      have hb_not : b ∉ F' := by
        intro hb'
        have hd := (Finset.mem_filter.1 hb').2
        exact Set.disjoint_left.1 hd (self_mem_cylSet hp b.1 (hpos b hbF))
          (self_mem_cylSet hp b.1 (hpos b hbF))
      have hsub' : F' ⊆ F.erase b := by
        intro a ha
        exact Finset.mem_erase.2 ⟨fun h => hb_not (h ▸ ha), (Finset.mem_filter.1 ha).1⟩
      have hcard' : F'.card ≤ n := by
        have h1 : F'.card ≤ (F.erase b).card := Finset.card_le_card hsub'
        have h2 : (F.erase b).card = F.card - 1 := Finset.card_erase_of_mem hbF
        omega
      obtain ⟨G', hG'F', hG'disj, hG'cov⟩ := ih F' hcard' (fun a ha => hpos a (Finset.mem_filter.1 ha).1)
      refine ⟨insert b G', Finset.insert_subset_iff.2 ⟨hbF, Subset.trans hG'F' (Finset.filter_subset _ _)⟩, ?_, ?_⟩
      · rw [Finset.coe_insert]
        apply hG'disj.insert
        intro a ha _
        exact ((Finset.mem_filter.1 (hG'F' ha)).2).symm
      · intro a haF
        by_cases hdisj : Disjoint (cylSet p a.1 a.2) (cylSet p b.1 b.2)
        · obtain ⟨c, hcG', hsub⟩ := hG'cov a (Finset.mem_filter.2 ⟨haF, hdisj⟩)
          exact ⟨c, Finset.mem_insert_of_mem hcG', hsub⟩
        · refine ⟨b, Finset.mem_insert_self b G', ?_⟩
          have hinter : (cylSet p b.1 b.2 ∩ cylSet p a.1 a.2).Nonempty := by
            rw [Set.not_disjoint_iff] at hdisj
            obtain ⟨u, hu1, hu2⟩ := hdisj
            exact ⟨u, hu2, hu1⟩
          exact cylSet_vitali_enlarge hp (hpos b hbF) (hpos a haF) (hbmax a haF) hinter
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

theorem volume_compact_le_Omega {d : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) {E : Set (SpaceTime d)}
    (hE : IsCompact E) (hsub : E ⊆ Omega p α f) :
    volume E ≤ ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p) / α * ∫ w, |f w|) := by
  classical
  have hEx : ∀ z ∈ E, ∃ r : ℝ, 0 < r ∧ α * volume.real (cylSet p z r) < ∫ w in cylSet p z r, |f w| :=
    fun z hz => hsub hz
  let rad : SpaceTime d → ℝ := fun z => if hz : z ∈ E then (hEx z hz).choose else 1
  have hrad : ∀ z ∈ E, 0 < rad z ∧ α * volume.real (cylSet p z (rad z)) < ∫ w in cylSet p z (rad z), |f w| := by
    intro z hz
    simp only [rad, dif_pos hz]
    exact (hEx z hz).choose_spec
  have hcov : E ⊆ ⋃ z ∈ E, cylSet p z (rad z) := by
    intro z hz
    exact mem_biUnion hz (self_mem_cylSet hp z (hrad z hz).1)
  obtain ⟨s, hsE, hsfin, hscov⟩ := hE.elim_finite_subcover_image (fun z _ => isOpen_cylSet p z (rad z)) hcov
  let F : Finset (SpaceTime d × ℝ) := hsfin.toFinset.image (fun z => (z, rad z))
  have hFpos : ∀ a ∈ F, 0 < a.2 := by
    intro a ha
    obtain ⟨z, hzs, rfl⟩ := Finset.mem_image.1 ha
    exact (hrad z (hsE (hsfin.mem_toFinset.1 hzs))).1
  have hFavg : ∀ a ∈ F, α * volume.real (cylSet p a.1 a.2) < ∫ w in cylSet p a.1 a.2, |f w| := by
    intro a ha
    obtain ⟨z, hzs, rfl⟩ := Finset.mem_image.1 ha
    exact (hrad z (hsE (hsfin.mem_toFinset.1 hzs))).2
  obtain ⟨G, hGF, hGdisj, hGcov⟩ := finite_vitali_aux hp F.card F le_rfl hFpos
  have hEcov : E ⊆ ⋃ b ∈ G, cylSet p b.1 (Lam p * b.2) := by
    intro z hz
    obtain ⟨y, hys, hzy⟩ := mem_iUnion₂.1 (hscov hz)
    obtain ⟨b, hbG, hsubb⟩ := hGcov (y, rad y)
      (Finset.mem_image.2 ⟨y, hsfin.mem_toFinset.2 hys, rfl⟩)
    exact mem_biUnion hbG (hsubb hzy)
  have h1 : volume E ≤ ∑ b ∈ G, volume (cylSet p b.1 (Lam p * b.2)) :=
    le_trans (measure_mono hEcov) (measure_biUnion_finset_le G _)
  have h2 : ∑ b ∈ G, volume (cylSet p b.1 (Lam p * b.2)) =
      ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p)) * ∑ b ∈ G, volume (cylSet p b.1 b.2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    exact volume_cylSet_scale p b.1 b.1 (Lam_pos p) (hFpos b (hGF hb))
  have h3 : ENNReal.ofReal α * ∑ b ∈ G, volume (cylSet p b.1 b.2) ≤ ENNReal.ofReal (∫ w, |f w|) := by
    rw [Finset.mul_sum]
    calc ∑ b ∈ G, ENNReal.ofReal α * volume (cylSet p b.1 b.2)
        ≤ ∑ b ∈ G, ∫⁻ w in cylSet p b.1 b.2, ‖f w‖ₑ := by
          apply Finset.sum_le_sum
          intro b hb
          have hbpos := hFpos b (hGF hb)
          rw [← ofReal_measureReal (volume_cylSet_ne_top p b.1 hbpos),
            ← ENNReal.ofReal_mul hα.le,
            ← ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn]
          apply ENNReal.ofReal_le_ofReal
          simpa [Real.norm_eq_abs] using (hFavg b (hGF hb)).le
      _ = ∫⁻ w in ⋃ b ∈ G, cylSet p b.1 b.2, ‖f w‖ₑ := by
          rw [← lintegral_biUnion_finset hGdisj (fun b _ => measurableSet_cylSet p b.1 b.2)]
      _ ≤ ∫⁻ w, ‖f w‖ₑ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ w, |f w|) := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm hf]; simp [Real.norm_eq_abs]
  have h4 : ∑ b ∈ G, volume (cylSet p b.1 b.2) ≤ ENNReal.ofReal (∫ w, |f w|) / ENNReal.ofReal α := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hα)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  calc volume E ≤ ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p)) * ∑ b ∈ G, volume (cylSet p b.1 b.2) := by
        rw [← h2]; exact h1
    _ ≤ ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p)) * (ENNReal.ofReal (∫ w, |f w|) / ENNReal.ofReal α) := by
        gcongr
    _ = ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p) / α * ∫ w, |f w|) := by
        rw [← ENNReal.ofReal_div_of_pos hα, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Lam_pos p).le _)]
        congr 1; ring

theorem volume_Omega_le {d : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) :
    volume (Omega p α f) ≤ ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p) / α * ∫ w, |f w|) := by
  rw [(isOpen_Omega hp hα hf).measure_eq_iSup_isCompact]
  refine iSup₂_le fun E hsub => iSup_le fun hE => ?_
  exact volume_compact_le_Omega hp hα hf hE hsub

theorem volume_univ_eq_top {d : ℕ} : volume (Set.univ : Set (SpaceTime d)) = ⊤ := by
  rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  have ht : volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
  rw [ht]
  have hx : volume (Set.univ : Set (Fin d → ℝ)) ≠ 0 := by
    have h1 : (0 : ENNReal) < volume (Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1)) := by
      rw [Real.volume_pi_Ioo]
      simp
    exact ne_of_gt (lt_of_lt_of_le h1 (measure_mono (subset_univ _)))
  exact ENNReal.mul_top hx

theorem Omega_compl_nonempty {d : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) : (Omega p α f)ᶜ.Nonempty := by
  rw [Set.nonempty_compl]
  intro hEq
  have h1 := volume_Omega_le hp hα hf
  rw [hEq, volume_univ_eq_top] at h1
  exact absurd (top_le_iff.1 h1) ENNReal.ofReal_ne_top

/-! Part 3: Anisotropic dyadic differentiation outside `Omega` -/

noncomputable def lev (p : ℝ) (k : ℤ) : ℤ := ⌊p * k⌋

noncomputable def dIdx {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) : (Fin d → ℤ) × ℤ :=
  (fun j => ⌊z.1 j * (2 : ℝ) ^ k⌋, ⌊z.2 * (2 : ℝ) ^ (lev p k)⌋)

theorem dFloor_coarse (y : ℝ) (e : ℤ) (n : ℕ) (N : ℤ) :
    N ≤ ⌊y * (2 : ℝ) ^ e⌋ ↔ N * 2 ^ n ≤ ⌊y * (2 : ℝ) ^ (e + n)⌋ := by
  rw [Int.le_floor, Int.le_floor, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [← mul_assoc, mul_le_mul_iff_of_pos_right (by positivity)]

theorem dFloor_det (y y' : ℝ) (e e' : ℤ) (h : e ≤ e')
    (hy : ⌊y * (2 : ℝ) ^ e'⌋ = ⌊y' * (2 : ℝ) ^ e'⌋) : ⌊y * (2 : ℝ) ^ e⌋ = ⌊y' * (2 : ℝ) ^ e⌋ := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have he : e' = e + n := by omega
  subst he
  apply le_antisymm
  · rw [dFloor_coarse y' e n, ← hy, ← dFloor_coarse]
  · rw [dFloor_coarse y e n, hy, ← dFloor_coarse]

theorem lev_mono {p : ℝ} (hp : 0 ≤ p) {k l : ℤ} (h : k ≤ l) : lev p k ≤ lev p l :=
  Int.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hp)

theorem dIdx_mono {d : ℕ} {p : ℝ} (hp : 0 ≤ p) {k l : ℤ} (h : k ≤ l) {z w : SpaceTime d}
    (hzw : dIdx p l w = dIdx p l z) : dIdx p k w = dIdx p k z := by
  simp only [dIdx, Prod.mk.injEq] at hzw ⊢
  exact ⟨funext fun j => dFloor_det _ _ _ _ h (congrFun hzw.1 j),
    dFloor_det _ _ _ _ (lev_mono hp h) hzw.2⟩

def dCell {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) : Set (SpaceTime d) :=
  {w | dIdx p k w = dIdx p k z}

theorem dFloor_iff (y : ℝ) (k M : ℤ) :
    ⌊y * (2 : ℝ) ^ k⌋ = M ↔ y ∈ Ico (M * (2 : ℝ) ^ (-k)) (M * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k)) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hb : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  have hab : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  have hy : y * 2 ^ k * 2 ^ (-k) = y := by rw [mul_assoc, hab, mul_one]
  have hM : (M : ℝ) * 2 ^ (-k) * 2 ^ k = M := by
    rw [mul_assoc, mul_comm (2 ^ (-k) : ℝ), hab, mul_one]
  have hb1 : (2 : ℝ) ^ (-k) * 2 ^ k = 1 := by rw [mul_comm, hab]
  rw [Int.floor_eq_iff, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := mul_le_mul_of_nonneg_right h1 hb.le
    have e2 := mul_lt_mul_of_pos_right h2 hb
    rw [hy] at e1 e2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have e1 := mul_le_mul_of_nonneg_right h1 ha.le
    have e2 := mul_lt_mul_of_pos_right h2 ha
    rw [hM] at e1
    rw [add_mul, hM, hb1] at e2
    exact ⟨by linarith, by linarith⟩

theorem dCell_eq_box {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) :
    dCell p k z =
      (Set.pi Set.univ (fun j : Fin d =>
        Ico ((dIdx p k z).1 j * (2 : ℝ) ^ (-k))
            ((dIdx p k z).1 j * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k)))) ×ˢ
      Ico ((dIdx p k z).2 * (2 : ℝ) ^ (-lev p k))
          ((dIdx p k z).2 * (2 : ℝ) ^ (-lev p k) + (2 : ℝ) ^ (-lev p k)) := by
  ext w
  simp only [dCell, mem_ofPred_eq, mem_prod, Set.mem_pi, mem_univ, true_implies]
  rw [Prod.ext_iff, funext_iff]
  simp only [dIdx, dFloor_iff]

theorem measurableSet_dCell {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) :
    MeasurableSet (dCell p k z) := by
  rw [dCell_eq_box]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod measurableSet_Ico

theorem interior_dCell_nonempty {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) :
    (interior (dCell p k z)).Nonempty := by
  rw [dCell_eq_box]
  set rx : ℝ := (2 : ℝ) ^ (-k)
  set rt : ℝ := (2 : ℝ) ^ (-lev p k)
  have hrx : 0 < rx := by positivity
  have hrt : 0 < rt := by positivity
  let U : Set (SpaceTime d) :=
    (Set.pi Set.univ (fun j : Fin d =>
      Ioo ((dIdx p k z).1 j * rx) ((dIdx p k z).1 j * rx + rx))) ×ˢ
    Ioo ((dIdx p k z).2 * rt) ((dIdx p k z).2 * rt + rt)
  have hUopen : IsOpen U := (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo
  refine ⟨(fun j => (dIdx p k z).1 j * rx + rx / 2, (dIdx p k z).2 * rt + rt / 2),
    interior_maximal ?_ hUopen ?_⟩
  · exact prod_mono (pi_mono fun _ _ => Ioo_subset_Ico_self) Ioo_subset_Ico_self
  · simp only [U, mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
    exact ⟨fun _ => ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem volume_real_dCell {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) :
    volume.real (dCell p k z) = ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-lev p k) := by
  rw [dCell_eq_box, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_pi_Ico, Real.volume_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

theorem dCell_shape (p : ℝ) (k : ℤ) :
    ((2 : ℝ) ^ (-k)) ^ p ≤ (2 : ℝ) ^ (-lev p k) ∧
      (2 : ℝ) ^ (-lev p k) ≤ 2 * ((2 : ℝ) ^ (-k)) ^ p := by
  rw [← Real.rpow_intCast 2 (-k), ← Real.rpow_intCast 2 (-lev p k),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 := Int.floor_le (p * k)
  have h2 := Int.sub_one_lt_floor (p * k)
  rw [← lev] at h1 h2
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
  · rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith

theorem dCell_nest {d : ℕ} {p : ℝ} (hp : 0 ≤ p) {k l : ℤ} (h : k ≤ l) {z w : SpaceTime d}
    (hne : (dCell p k z ∩ dCell p l w).Nonempty) : dCell p l w ⊆ dCell p k z := by
  obtain ⟨u, hu1, hu2⟩ := hne
  intro v hv
  simp only [dCell, mem_ofPred_eq] at *
  rw [dIdx_mono hp h hv, ← dIdx_mono hp h hu2, hu1]

theorem dCell_subset_closedBall {d : ℕ} {p : ℝ} (k : ℤ) (z : SpaceTime d) {ε : ℝ}
    (h1 : (2 : ℝ) ^ (-k) ≤ ε) (h2 : (2 : ℝ) ^ (-lev p k) ≤ ε) :
    dCell p k z ⊆ closedBall z ε := by
  intro w hw
  have hz : z ∈ dCell p k z := rfl
  rw [dCell_eq_box] at hz hw
  simp only [mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ico] at hz hw
  rw [mem_closedBall, Prod.dist_eq, max_le_iff]
  have hε : 0 ≤ ε := le_trans (by positivity) h1
  refine ⟨(dist_pi_le_iff hε).2 fun j => ?_, ?_⟩
  · rw [Real.dist_eq, abs_le]
    have := hz.1 j; have := hw.1 j
    constructor <;> linarith
  · rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]

theorem exists_fine_dyadic (p : ℝ) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℤ, 0 ≤ k ∧ (2 : ℝ) ^ (-k) ≤ ε ∧ (2 : ℝ) ^ (-lev p k) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hn' : (2 : ℝ) ^ (-(n : ℤ)) ≤ ε := by
    rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]; exact hn.le
  set k : ℤ := max 0 (max (n : ℤ) ⌈(n : ℝ) / p⌉)
  refine ⟨k, le_max_left _ _, ?_, ?_⟩
  · have hkn : (n : ℤ) ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hn'
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) hn'
    have hk2 : ⌈(n : ℝ) / p⌉ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have hc : (n : ℝ) / p ≤ (k : ℝ) :=
      le_trans (Int.le_ceil _) (by exact_mod_cast hk2)
    have : (n : ℤ) ≤ lev p k := by
      rw [lev, Int.le_floor]
      rw [div_le_iff₀ hp] at hc
      push_cast; linarith
    omega

theorem dCell_covering {d : ℕ} (p : ℝ) (hp : 0 < p) (s : Set (SpaceTime d))
    (f : SpaceTime d → Set (Set (SpaceTime d)))
    (h1 : ∀ x ∈ s, f x ⊆ {t | ∃ k : ℤ, 0 ≤ k ∧ t = dCell p k x})
    (h2 : ∀ x ∈ s, ∀ ε > (0 : ℝ), ∃ t ∈ f x, t ⊆ closedBall x ε) :
    ∃ t : Set (SpaceTime d × Set (SpaceTime d)), (∀ q ∈ t, q.1 ∈ s) ∧
      (t.PairwiseDisjoint fun q ↦ q.2) ∧
      (∀ q ∈ t, q.2 ∈ f q.1) ∧ volume (s \ ⋃ q ∈ t, q.2) = 0 := by
  classical
  have hex : ∀ x ∈ s, ∃ n : ℕ, dCell p (n : ℤ) x ∈ f x := by
    intro x hx
    obtain ⟨t, ht, -⟩ := h2 x hx 1 one_pos
    obtain ⟨k, hk, rfl⟩ := h1 x hx ht
    exact ⟨k.toNat, by rwa [Int.toNat_of_nonneg hk]⟩
  let lv : SpaceTime d → ℤ := fun x => if hx : x ∈ s then (Nat.find (hex x hx) : ℤ) else 0
  let C : SpaceTime d → Set (SpaceTime d) := fun x => dCell p (lv x) x
  have hlv0 : ∀ x, 0 ≤ lv x := by intro x; simp only [lv]; split_ifs <;> omega
  have hCf : ∀ x ∈ s, C x ∈ f x := by
    intro x hx; simp only [C, lv, dif_pos hx]; exact Nat.find_spec (hex x hx)
  have hex2 : ∀ x ∈ s, ∃ n : ℕ, ∃ y ∈ s, x ∈ C y ∧ lv y = n := by
    intro x hx
    exact ⟨(lv x).toNat, x, hx, rfl, by have := hlv0 x; omega⟩
  let top0 : SpaceTime d → SpaceTime d := fun x =>
    if hx : x ∈ s then (Nat.find_spec (hex2 x hx)).choose else x
  have htop0 : ∀ x ∈ s, top0 x ∈ s ∧ x ∈ C (top0 x) ∧
      ∀ w ∈ s, x ∈ C w → lv (top0 x) ≤ lv w := by
    intro x hx
    have hs := (Nat.find_spec (hex2 x hx)).choose_spec
    simp only [top0, dif_pos hx]
    refine ⟨hs.1, hs.2.1, fun w hw hxw => ?_⟩
    rw [hs.2.2]
    have := Nat.find_min' (hex2 x hx) (m := (lv w).toNat)
      ⟨w, hw, hxw, by have := hlv0 w; omega⟩
    have := hlv0 w
    omega
  have hmax : ∀ x ∈ s, ∀ w ∈ s, (C (top0 x) ∩ C w).Nonempty → C w ⊆ C (top0 x) := by
    intro x hx w hw hne
    obtain ⟨_, hxy, hmin⟩ := htop0 x hx
    have hle : lv (top0 x) ≤ lv w := by
      by_cases hl : lv w ≤ lv (top0 x)
      · have hsub : C (top0 x) ⊆ C w := dCell_nest hp.le hl (by rwa [inter_comm] at hne)
        exact hmin w hw (hsub hxy)
      · omega
    exact dCell_nest hp.le hle hne
  let rep : Set (SpaceTime d) → SpaceTime d := fun M =>
    if h : ∃ y ∈ s, C y = M then h.choose else 0
  have hrep : ∀ y ∈ s, rep (C y) ∈ s ∧ C (rep (C y)) = C y := by
    intro y hy
    have h : ∃ y' ∈ s, C y' = C y := ⟨y, hy, rfl⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  let top : SpaceTime d → SpaceTime d := fun x => rep (C (top0 x))
  have htop : ∀ x ∈ s, top x ∈ s ∧ C (top x) = C (top0 x) := fun x hx =>
    hrep _ (htop0 x hx).1
  refine ⟨{q | ∃ x ∈ s, q = (top x, C (top x))}, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨x, hx, rfl⟩; exact (htop x hx).1
  · rintro q ⟨x, hx, rfl⟩ q' ⟨x', hx', rfl⟩ hne
    simp only [Function.onFun]
    by_cases heq : C (top x) = C (top x')
    · exfalso; apply hne
      have : top x = top x' := by
        simp only [top]; rw [← (htop x hx).2, ← (htop x' hx').2, heq]
      rw [this]
    · rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hc
      have hc' := Set.nonempty_iff_ne_empty.2 hc
      rw [(htop x hx).2, (htop x' hx').2] at hc' heq
      apply heq
      exact Subset.antisymm
        (hmax x' hx' _ (htop0 x hx).1 (by rwa [inter_comm] at hc'))
        (hmax x hx _ (htop0 x' hx').1 hc')
  · rintro q ⟨x, hx, rfl⟩; exact hCf _ (htop x hx).1
  · have : s \ ⋃ q ∈ {q | ∃ x ∈ s, q = (top x, C (top x))}, q.2 = ∅ := by
      rw [Set.sdiff_eq_empty]
      intro x hx
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨(top x, C (top x)), ⟨x, hx, rfl⟩, ?_⟩
      rw [(htop x hx).2]; exact (htop0 x hx).2.1
    rw [this, measure_empty]

noncomputable def dyadicVF (d : ℕ) (p : ℝ) (hp : 0 < p) :
    VitaliFamily (volume : Measure (SpaceTime d)) where
  setsAt z := {s | ∃ k : ℤ, 0 ≤ k ∧ s = dCell p k z}
  measurableSet := by rintro z s ⟨k, -, rfl⟩; exact measurableSet_dCell p k z
  nonempty_interior := by rintro z s ⟨k, -, rfl⟩; exact interior_dCell_nonempty p k z
  nontrivial := by
    intro z ε hε
    obtain ⟨k, hk, h1, h2⟩ := exists_fine_dyadic p hp hε
    exact ⟨_, ⟨k, hk, rfl⟩, dCell_subset_closedBall k z h1 h2⟩
  covering := dCell_covering p hp

/-- Constant relating exact cylinder volume to contained dyadic cell volume. -/
noncomputable def C_diff (d : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ d * (max 1 ((4 : ℝ) ^ p⁻¹)) ^ ((d : ℝ) + p)

theorem dCell_subset_cylSet {d : ℕ} {p : ℝ} (hp : 0 < p) (k : ℤ) (z : SpaceTime d) :
    dCell p k z ⊆ cylSet p z (max 1 ((4 : ℝ) ^ p⁻¹) * (2 : ℝ) ^ (-k)) := by
  set M : ℝ := max 1 ((4 : ℝ) ^ p⁻¹)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM4 : (4 : ℝ) ≤ M ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
      (le_max_right 1 ((4 : ℝ) ^ p⁻¹)) hp.le
    rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 4) hp.ne'] at h
  set r : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := by positivity
  intro w hw
  have hz : z ∈ dCell p k z := rfl
  rw [dCell_eq_box] at hz hw
  simp only [mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ico] at hz hw
  simp only [cylSet, mem_prod, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have h1 := hz.1 j; have h2 := hw.1 j
    have hMr : r ≤ M * r := by nlinarith
    constructor <;> linarith
  · have hsh := (dCell_shape p k).2
    have hMp : 2 * r ^ p ≤ (M * r) ^ p / 2 := by
      rw [Real.mul_rpow (by linarith) hr.le]
      have : 0 < r ^ p := Real.rpow_pos_of_pos hr p
      nlinarith
    linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
  · have hsh := (dCell_shape p k).2
    have hMp : 2 * r ^ p ≤ (M * r) ^ p / 2 := by
      rw [Real.mul_rpow (by linarith) hr.le]
      have : 0 < r ^ p := Real.rpow_pos_of_pos hr p
      nlinarith
    linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]

theorem diff_ae_Omega_compl {d : ℕ} {p α : ℝ} (hp : 0 < p)
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) :
    ∀ᵐ z ∂volume, z ∉ Omega p α f → |f z| ≤ C_diff d p * α := by
  have h := (dyadicVF d p hp).ae_tendsto_average (f := fun w => |f w|) hf.abs.locallyIntegrable
  filter_upwards [h] with z hz hnot
  apply le_of_tendsto hz
  filter_upwards [(dyadicVF d p hp).eventually_filterAt_mem_setsAt z] with a ha
  obtain ⟨k, -, rfl⟩ := ha
  rw [setAverage_eq, smul_eq_mul]
  have hpos : 0 < volume.real (dCell p k z) := by rw [volume_real_dCell]; positivity
  rw [inv_mul_le_iff₀ hpos, mul_comm]
  set M : ℝ := max 1 ((4 : ℝ) ^ p⁻¹)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set r : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := by positivity
  have hle_cyl : ∫ w in cylSet p z (M * r), |f w| ≤ α * volume.real (cylSet p z (M * r)) := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨M * r, mul_pos hMpos hr, hgt⟩
  have hvol : volume.real (cylSet p z (M * r)) ≤ C_diff d p * volume.real (dCell p k z) := by
    rw [volume_real_cylSet p z (mul_pos hMpos hr), volume_real_dCell,
      Real.mul_rpow hMpos.le hr.le, Real.rpow_add hr, Real.rpow_natCast, C_diff]
    have hsh := (dCell_shape p k).1
    have h1 : 0 ≤ (2 : ℝ) ^ d * M ^ ((d : ℝ) + p) * r ^ d := by positivity
    calc (2 : ℝ) ^ d * (M ^ ((d : ℝ) + p) * (r ^ d * r ^ p))
        = ((2 : ℝ) ^ d * M ^ ((d : ℝ) + p) * r ^ d) * r ^ p := by ring
      _ ≤ ((2 : ℝ) ^ d * M ^ ((d : ℝ) + p) * r ^ d) * (2 : ℝ) ^ (-lev p k) :=
          mul_le_mul_of_nonneg_left hsh h1
      _ = _ := by ring
  have hα0 : 0 ≤ α := by
    by_contra hneg
    have h0 : 0 ≤ ∫ w in cylSet p z (M * r), |f w| := integral_nonneg fun _ => abs_nonneg _
    have hv := volume_real_cylSet_pos p z (mul_pos hMpos hr)
    nlinarith
  calc ∫ w in dCell p k z, |f w|
      ≤ ∫ w in cylSet p z (M * r), |f w| :=
        setIntegral_mono_set hf.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
          (dCell_subset_cylSet hp k z).eventuallyLE
    _ ≤ α * volume.real (cylSet p z (M * r)) := hle_cyl
    _ ≤ α * (C_diff d p * volume.real (dCell p k z)) := mul_le_mul_of_nonneg_left hvol hα0
    _ = C_diff d p * α * volume.real (dCell p k z) := by ring

/-! Part 4: Anisotropic Whitney covering of `Omega` with exact cylinders -/

/-- Anisotropic quasi-distance from `z` to `Omega^c`. -/
noncomputable def distCompl {d : ℕ} (p : ℝ) (Ω : Set (SpaceTime d)) (z : SpaceTime d) : ℝ :=
  sInf (rho p z '' Ωᶜ)

theorem distCompl_bddBelow {d : ℕ} (p : ℝ) (Ω : Set (SpaceTime d)) (z : SpaceTime d) :
    BddBelow (rho p z '' Ωᶜ) :=
  ⟨0, by rintro _ ⟨w, -, rfl⟩; exact rho_nonneg p z w⟩

theorem distCompl_nonneg {d : ℕ} (p : ℝ) (Ω : Set (SpaceTime d)) (z : SpaceTime d) :
    0 ≤ distCompl p Ω z :=
  Real.sInf_nonneg (by rintro _ ⟨w, -, rfl⟩; exact rho_nonneg p z w)

theorem distCompl_le {d : ℕ} (p : ℝ) (Ω : Set (SpaceTime d)) (z : SpaceTime d)
    {w : SpaceTime d} (hw : w ∈ Ωᶜ) : distCompl p Ω z ≤ rho p z w :=
  csInf_le (distCompl_bddBelow p Ω z) ⟨w, hw, rfl⟩

theorem distCompl_pos {d : ℕ} {p : ℝ} (hp : 0 < p) {Ω : Set (SpaceTime d)}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {z : SpaceTime d} (hz : z ∈ Ω) :
    0 < distCompl p Ω z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  set r : ℝ := min (ε / 2) ((ε / 2) ^ p⁻¹)
  have hr : 0 < r := lt_min (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hsub : cylSet p z r ⊆ Ω := by
    intro w hw
    apply hball
    rw [mem_cylSet_iff hp z w hr] at hw
    rw [mem_ball, dist_comm, Prod.dist_eq, max_lt_iff]
    simp only [rho, max_lt_iff] at hw
    refine ⟨lt_of_lt_of_le hw.1 (le_trans (min_le_left _ _) (by linarith)), ?_⟩
    have ht1 : (2 * |z.2 - w.2|) ^ p⁻¹ < (ε / 2) ^ p⁻¹ := lt_of_lt_of_le hw.2 (min_le_right _ _)
    have ht2 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) ht1 hp
    rw [Real.rpow_inv_rpow (by positivity) hp.ne', Real.rpow_inv_rpow (by linarith) hp.ne'] at ht2
    rw [Real.dist_eq]
    linarith
  have hle : r ≤ distCompl p Ω z := by
    apply le_csInf (hΩc.image _)
    rintro _ ⟨w, hw, rfl⟩
    by_contra hlt
    push Not at hlt
    exact hw (hsub ((mem_cylSet_iff hp z w hr).2 hlt))
  exact lt_of_lt_of_le hr hle

theorem exists_compl_lt {d : ℕ} {p : ℝ} (hp : 0 < p) {Ω : Set (SpaceTime d)}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {z : SpaceTime d} (hz : z ∈ Ω) :
    ∃ w ∈ Ωᶜ, rho p z w < 2 * distCompl p Ω z := by
  have hpos := distCompl_pos hp hΩ hΩc hz
  have hlt : distCompl p Ω z < 2 * distCompl p Ω z := by linarith
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hΩc.image _) hlt
  exact ⟨w, hw, hy⟩

theorem distCompl_quasi_lip {d : ℕ} {p : ℝ} (hp : 0 < p) {Ω : Set (SpaceTime d)}
    (hΩc : Ωᶜ.Nonempty) (z z' : SpaceTime d) :
    distCompl p Ω z ≤ K p * (rho p z z' + distCompl p Ω z') := by
  have hK := K_pos hp
  have hle : distCompl p Ω z / K p - rho p z z' ≤ distCompl p Ω z' := by
    apply le_csInf (hΩc.image _)
    rintro _ ⟨w, hw, rfl⟩
    have h1 : distCompl p Ω z ≤ rho p z w := distCompl_le p Ω z hw
    have h2 : rho p z w ≤ K p * (rho p z z' + rho p z' w) := rho_triangle hp z z' w
    have h3 : distCompl p Ω z / K p ≤ rho p z z' + rho p z' w :=
      (div_le_iff₀ hK).2 (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left (show distCompl p Ω z / K p ≤ rho p z z' + distCompl p Ω z' by linarith) hK.le
  rwa [mul_div_cancel₀ _ hK.ne'] at this

/-- Small Whitney radius factor `eps(p) = 1 / (8 * K(p)^3)`. -/
noncomputable def wEps (p : ℝ) : ℝ := 1 / (8 * (K p) ^ 3)

/-- Whitney dilation factor `gam(p) = 4 * K(p)^2`. -/
noncomputable def wGam (p : ℝ) : ℝ := 4 * (K p) ^ 2

theorem wEps_pos {p : ℝ} (hp : 0 < p) : 0 < wEps p := by
  unfold wEps; have := K_pos hp; positivity

theorem wGam_pos {p : ℝ} (hp : 0 < p) : 0 < wGam p := by
  unfold wGam; have := K_pos hp; positivity

theorem wGam_mul_wEps {p : ℝ} (hp : 0 < p) : wGam p * wEps p = 1 / (2 * K p) := by
  unfold wGam wEps
  have hK : K p ≠ 0 := (K_pos hp).ne'
  field_simp; ring

/-- Overlap multiplicity bound depending only on `d` and `p`. -/
noncomputable def N_ov (d : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((32 * (K p) ^ 5) ^ ((d : ℝ) + p))

/-- Average upper bound factor on Whitney cylinders, depending only on `d` and `p`. -/
noncomputable def C_avg (d : ℕ) (p : ℝ) : ℝ :=
  (6 * (K p) ^ 2) ^ ((d : ℝ) + p)

/-- Unified constant `C(d, p)` independent of `f` and `alpha`. -/
noncomputable def C_main (d : ℕ) (p : ℝ) : ℝ :=
  max 2 (max (C_diff d p) (max (((N_ov d p : ℝ) + 2) * C_avg d p) ((wGam p * Lam p) ^ ((d : ℝ) + p))))

theorem C_main_pos (d : ℕ) (p : ℝ) : 0 < C_main d p :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem two_le_C_main (d : ℕ) (p : ℝ) : (2 : ℝ) ≤ C_main d p := le_max_left _ _

theorem one_le_C_main (d : ℕ) (p : ℝ) : (1 : ℝ) ≤ C_main d p :=
  le_trans (by norm_num) (two_le_C_main d p)

theorem C_diff_le_C_main (d : ℕ) (p : ℝ) : C_diff d p ≤ C_main d p :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem Nov_Cavg_le_C_main (d : ℕ) (p : ℝ) :
    ((N_ov d p : ℝ) + 2) * C_avg d p ≤ C_main d p :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem measure_const_le_C_main (d : ℕ) (p : ℝ) :
    (wGam p * Lam p) ^ ((d : ℝ) + p) ≤ C_main d p :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Existence of a countable anisotropic Whitney covering of a nonempty proper open set `Omega`. -/
theorem whitney_covering {d : ℕ} {p : ℝ} (hp : 0 < p) {Ω : Set (SpaceTime d)}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ S : Set (SpaceTime d), S ⊆ Ω ∧ S.Countable ∧
      S.PairwiseDisjoint (fun z => cylSet p z (wEps p * distCompl p Ω z)) ∧
      (∀ z ∈ S, cylSet p z (wGam p * wEps p * distCompl p Ω z) ⊆ Ω) ∧
      (Ω ⊆ ⋃ z ∈ S, cylSet p z (wGam p * wEps p * distCompl p Ω z)) ∧
      (∀ y : SpaceTime d, ∃ s : Finset S,
        (∀ z : S, y ∈ cylSet p z.1 (wGam p * wEps p * distCompl p Ω z.1) → z ∈ s) ∧
        s.card ≤ N_ov d p) := by
  classical
  let rad : SpaceTime d → ℝ := distCompl p Ω
  let small : SpaceTime d → Set (SpaceTime d) := fun z => cylSet p z (wEps p * rad z)
  let big : SpaceTime d → Set (SpaceTime d) := fun z => cylSet p z (wGam p * wEps p * rad z)
  let 𝒮 : Set (Set (SpaceTime d)) := {T | T ⊆ Ω ∧ T.PairwiseDisjoint small}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ T ∈ c, T ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun T hT => (hc hT).1, ?_⟩, fun T hT => subset_sUnion_of_mem hT⟩
    intro z1 hz1 z2 hz2 hne
    obtain ⟨T1, hT1, hz1'⟩ := mem_sUnion.1 hz1
    obtain ⟨T2, hT2, hz2'⟩ := mem_sUnion.1 hz2
    rcases hch.total hT1 hT2 with h12 | h21
    · exact (hc hT2).2 (h12 hz1') hz2' hne
    · exact (hc hT1).2 hz1' (h21 hz2') hne
  obtain ⟨S, hSmem, hSmax⟩ := zorn_subset 𝒮 hchain
  obtain ⟨hSsub, hSdisj⟩ := hSmem
  have hK1 : 1 < K p := one_lt_K hp
  have hKpos : 0 < K p := K_pos hp
  have hGE : wGam p * wEps p = 1 / (2 * K p) := wGam_mul_wEps hp
  have hScount : S.Countable :=
    hSdisj.countable_of_isOpen
      (fun z _ => isOpen_cylSet p z _)
      (fun z hz => ⟨z, self_mem_cylSet hp z (mul_pos (wEps_pos hp) (distCompl_pos hp hΩ hΩc (hSsub hz)))⟩)
  have hbig_sub : ∀ z ∈ S, big z ⊆ Ω := by
    intro z hz w hw
    have hrz := distCompl_pos hp hΩ hΩc (hSsub hz)
    have hGElt : wGam p * wEps p < 1 := by rw [hGE, div_lt_one (by linarith)]; linarith
    rw [mem_cylSet_iff hp z w (mul_pos (mul_pos (wGam_pos hp) (wEps_pos hp)) hrz)] at hw
    by_contra hnot
    have := distCompl_le p Ω z hnot
    nlinarith
  have hcov : Ω ⊆ ⋃ z ∈ S, big z := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact mem_biUnion hyS (self_mem_cylSet hp y (mul_pos (mul_pos (wGam_pos hp) (wEps_pos hp))
        (distCompl_pos hp hΩ hΩc hy)))
    · have hnot : ¬ (insert y S).PairwiseDisjoint small := by
        intro hpd
        have hmem : insert y S ∈ 𝒮 := ⟨Set.insert_subset hy hSsub, hpd⟩
        have hsub := hSmax hmem (subset_insert y S)
        exact hyS (hsub (mem_insert y S))
      have hex : ∃ z ∈ S, ¬ Disjoint (small y) (small z) := by
        by_contra hall
        push Not at hall
        apply hnot
        exact hSdisj.insert fun z hz _ => hall z hz
      obtain ⟨z, hzS, hnd⟩ := hex
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨u, huy, huz⟩ := hnd
      have hry := distCompl_pos hp hΩ hΩc hy
      have hrz := distCompl_pos hp hΩ hΩc (hSsub hzS)
      rw [mem_cylSet_iff hp y u (mul_pos (wEps_pos hp) hry)] at huy
      rw [mem_cylSet_iff hp z u (mul_pos (wEps_pos hp) hrz)] at huz
      have hrho : rho p y z < K p * wEps p * (rad y + rad z) := by
        have h1 := rho_triangle hp y u z
        rw [rho_symm p u z] at h1
        have h2 : rho p y u + rho p z u < wEps p * (rad y + rad z) := by linarith
        calc rho p y z ≤ K p * (rho p y u + rho p z u) := h1
          _ < K p * (wEps p * (rad y + rad z)) := mul_lt_mul_of_pos_left h2 hKpos
          _ = K p * wEps p * (rad y + rad z) := by ring
      have hK2e : (K p) ^ 2 * wEps p = 1 / (8 * K p) := by
        unfold wEps; field_simp [hKpos.ne']
      have hKe_lt : K p * wEps p ≤ 1 / 8 := by
        unfold wEps
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (K p) ^ 2 := by nlinarith
        nlinarith
      have hK2e_lt : (K p) ^ 2 * wEps p ≤ 1 / 8 := by
        rw [hK2e, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hry_le : rad y ≤ 3 * K p * rad z := by
        have hlip := distCompl_quasi_lip hp hΩc y z
        have h1 : rad y ≤ K p * (K p * wEps p * (rad y + rad z) + rad z) :=
          le_trans hlip (mul_le_mul_of_nonneg_left (add_le_add hrho.le le_rfl) hKpos.le)
        have h2 : (1 - (K p) ^ 2 * wEps p) * rad y ≤ ((K p) ^ 2 * wEps p + K p) * rad z := by
          nlinarith
        have h3 : (7 / 8 : ℝ) * rad y ≤ (1 / 8 + K p) * rad z := by nlinarith
        nlinarith
      refine mem_biUnion hzS ?_
      rw [mem_cylSet_iff hp z y (mul_pos (mul_pos (wGam_pos hp) (wEps_pos hp)) hrz), rho_symm]
      have hsum : rad y + rad z ≤ 4 * K p * rad z := by nlinarith
      have hstep : K p * wEps p * (rad y + rad z) ≤ wGam p * wEps p * rad z := by
        unfold wGam
        have : 0 ≤ K p * wEps p := mul_nonneg hKpos.le (wEps_pos hp).le
        calc K p * wEps p * (rad y + rad z)
            ≤ K p * wEps p * (4 * K p * rad z) := mul_le_mul_of_nonneg_left hsum this
          _ = 4 * (K p) ^ 2 * wEps p * rad z := by ring
      exact lt_of_lt_of_le hrho hstep
  have hov : ∀ y : SpaceTime d, ∃ s : Finset S,
      (∀ z : S, y ∈ big z.1 → z ∈ s) ∧ s.card ≤ N_ov d p := by
    intro y
    by_cases hy : y ∈ Ω
    · have hry := distCompl_pos hp hΩ hΩc hy
      have hcard_le : ∀ F : Finset S, (∀ z ∈ F, y ∈ big z.1) → F.card ≤ N_ov d p := by
        intro F hF
        set B := cylSet p y (2 * K p * rad y)
        have hBpos : 0 < 2 * K p * rad y := by positivity
        have hrad_cmp : ∀ z ∈ F, rad y / (2 * K p) < rad z.1 ∧ rad z.1 < 2 * K p * rad y := by
          intro z hzF
          have hrz := distCompl_pos hp hΩ hΩc (hSsub z.2)
          have hmem := hF z hzF
          rw [mem_cylSet_iff hp z.1 y (mul_pos (mul_pos (wGam_pos hp) (wEps_pos hp)) hrz), hGE] at hmem
          have h1 := distCompl_quasi_lip hp hΩc y z.1
          rw [rho_symm] at h1
          have h2 := distCompl_quasi_lip hp hΩc z.1 y
          have hKrho : K p * rho p z.1 y < (1 / 2 : ℝ) * rad z.1 := by
            have := mul_lt_mul_of_pos_left hmem hKpos
            have heq : K p * (1 / (2 * K p) * rad z.1) = 1 / 2 * rad z.1 := by
              field_simp [hKpos.ne']
            linarith
          constructor
          · rw [div_lt_iff₀ (by positivity)]
            nlinarith
          · nlinarith
        have hsubB : ∀ z ∈ F, small z.1 ⊆ B := by
          intro z hzF u hu
          have hrz := distCompl_pos hp hΩ hΩc (hSsub z.2)
          have hcmp := hrad_cmp z hzF
          have hmem := hF z hzF
          rw [mem_cylSet_iff hp z.1 y (mul_pos (mul_pos (wGam_pos hp) (wEps_pos hp)) hrz), hGE] at hmem
          rw [mem_cylSet_iff hp z.1 u (mul_pos (wEps_pos hp) hrz)] at hu
          rw [mem_cylSet_iff hp y u hBpos]
          have htri := rho_triangle hp y z.1 u
          rw [rho_symm p y z.1] at htri
          have hKe : K p * wEps p < 1 / 2 := by
            unfold wEps
            rw [mul_one_div, div_lt_iff₀ (by positivity)]
            have : (1 : ℝ) < (K p) ^ 2 := by nlinarith
            nlinarith
          have hsum_r : rho p z.1 y + rho p z.1 u < (1 / (2 * K p) + wEps p) * rad z.1 := by linarith
          have hcoeff : K p * (1 / (2 * K p) + wEps p) = 1 / 2 + K p * wEps p := by
            field_simp [hKpos.ne']
          have hlt1 : rho p y u < (1 / 2 + K p * wEps p) * rad z.1 := by
            calc rho p y u ≤ K p * (rho p z.1 y + rho p z.1 u) := htri
              _ < K p * ((1 / (2 * K p) + wEps p) * rad z.1) := mul_lt_mul_of_pos_left hsum_r hKpos
              _ = (1 / 2 + K p * wEps p) * rad z.1 := by rw [← mul_assoc, hcoeff]
          nlinarith
        have hvol_low : ∀ z ∈ F,
            volume.real B ≤ (32 * (K p) ^ 5) ^ ((d : ℝ) + p) * volume.real (small z.1) := by
          intro z hzF
          have hrz := distCompl_pos hp hΩ hΩc (hSsub z.2)
          have hcmp := (hrad_cmp z hzF).1
          have hrad_ineq : 2 * K p * rad y ≤ 32 * (K p) ^ 5 * (wEps p * rad z.1) := by
            unfold wEps
            have hsimp : 32 * (K p) ^ 5 * (1 / (8 * (K p) ^ 3) * rad z.1) = 4 * (K p) ^ 2 * rad z.1 := by
              field_simp [hKpos.ne']; ring
            rw [hsimp]
            have h4 : 2 * K p * rad y < 4 * (K p) ^ 2 * rad z.1 := by
              have := (div_lt_iff₀ (by positivity)).1 hcmp
              nlinarith
            linarith
          have hmon : volume.real B ≤ volume.real (cylSet p y (32 * (K p) ^ 5 * (wEps p * rad z.1))) := by
            have hwEps := wEps_pos hp
            rw [volume_real_cylSet p y hBpos, volume_real_cylSet p y (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hBpos.le hrad_ineq (by positivity)) (by positivity)
          rw [volume_real_cylSet_scale p y z.1 (by positivity) (mul_pos (wEps_pos hp) hrz)] at hmon
          exact hmon
        have hFdisj : (F : Set S).PairwiseDisjoint (fun z => small z.1) := by
          intro z1 _ z2 _ hne
          exact hSdisj z1.2 z2.2 (fun h => hne (Subtype.ext h))
        have hsum_le : ∑ z ∈ F, volume.real (small z.1) ≤ volume.real B := by
          have h1 : volume (⋃ z ∈ F, small z.1) ≤ volume B :=
            measure_mono (Set.iUnion₂_subset hsubB)
          rw [measure_biUnion_finset hFdisj (fun z _ => measurableSet_cylSet p z.1 _)] at h1
          have h2 := ENNReal.toReal_mono (volume_cylSet_ne_top p y hBpos) h1
          rw [ENNReal.toReal_sum (fun z _ => volume_cylSet_ne_top p z.1
            (mul_pos (wEps_pos hp) (distCompl_pos hp hΩ hΩc (hSsub z.2))))] at h2
          exact h2
        have htot : (F.card : ℝ) * volume.real B ≤
            (32 * (K p) ^ 5) ^ ((d : ℝ) + p) * volume.real B := by
          calc (F.card : ℝ) * volume.real B
              = ∑ _z ∈ F, volume.real B := by simp
            _ ≤ ∑ z ∈ F, (32 * (K p) ^ 5) ^ ((d : ℝ) + p) * volume.real (small z.1) :=
                Finset.sum_le_sum hvol_low
            _ = (32 * (K p) ^ 5) ^ ((d : ℝ) + p) * ∑ z ∈ F, volume.real (small z.1) := by
                rw [Finset.mul_sum]
            _ ≤ (32 * (K p) ^ 5) ^ ((d : ℝ) + p) * volume.real B :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have hVBpos : 0 < volume.real B := volume_real_cylSet_pos p y hBpos
        have hreal : (F.card : ℝ) ≤ (32 * (K p) ^ 5) ^ ((d : ℝ) + p) :=
          le_of_mul_le_mul_right htot hVBpos
        exact Nat.le_floor hreal
      have hfin : {z : S | y ∈ big z.1}.Finite := by
        by_contra hinf
        obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N_ov d p + 1)
        have := hcard_le F (fun z hz => hFsub hz)
        omega
      refine ⟨hfin.toFinset, fun z hz => hfin.mem_toFinset.2 hz, ?_⟩
      exact hcard_le hfin.toFinset (fun z hz => hfin.mem_toFinset.1 hz)
    · refine ⟨∅, fun z hz => absurd (hbig_sub z.1 z.2 hz) hy, by simp⟩
  exact ⟨S, hSsub, hScount, hSdisj, hbig_sub, hcov, hov⟩

/-! Part 5: Putting everything together for `OMA.S_mo_430370_c3.main` -/

theorem solves : type_of% @OMA.S_mo_430370_c3.main := by
  classical
  intro d p hd hp
  refine ⟨C_main d p, N_ov d p, C_main_pos d p, fun α hα f hf => ?_⟩
  set Ω := Omega p α f
  have hΩopen : IsOpen Ω := isOpen_Omega hp hα hf
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  have hΩvol : volume Ω ≤ ENNReal.ofReal ((Lam p) ^ ((d : ℝ) + p) / α * ∫ w, |f w|) :=
    volume_Omega_le hp hα hf
  have hΩne_top : volume Ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hΩvol ENNReal.ofReal_lt_top)
  have hΩc : Ωᶜ.Nonempty := Omega_compl_nonempty hp hα hf
  -- Base case: Omega is empty
  by_cases hΩemp : Ω = ∅
  · refine ⟨Empty, inferInstance, Empty.elim, f, Empty.elim, ?_, ?_, hf, ?_, ?_,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      ⟨summable_empty, ?_⟩, ⟨summable_empty, ?_⟩⟩
    · intro z; exact ⟨∅, fun i => i.elim, by simp⟩
    · intro z; simp
    · filter_upwards [diff_ae_Omega_compl hp (α := α) hf] with z hz
      have hnot : z ∉ Ω := by rw [hΩemp]; exact notMem_empty z
      have h1 := hz hnot
      have h2 := C_diff_le_C_main d p
      nlinarith
    · have h0 : 0 ≤ ∫ z, |f z| := integral_nonneg fun _ => abs_nonneg _
      have h1 := one_le_C_main d p
      nlinarith
    · simp only [tsum_empty]
      exact mul_nonneg (C_main_pos d p).le (integral_nonneg fun _ => abs_nonneg _)
    · simp only [tsum_empty]
      exact mul_nonneg (div_nonneg (C_main_pos d p).le hα.le) (integral_nonneg fun _ => abs_nonneg _)
  -- Main case: Omega is nonempty and proper
  obtain ⟨S, hSsub, hScount, hSdisj, hbig_sub, hcov, hov⟩ := whitney_covering hp hΩopen hΩc
  have : Countable S := hScount.to_subtype
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat S
  let rad : SpaceTime d → ℝ := distCompl p Ω
  have hrad_pos : ∀ i : S, 0 < rad i.1 := fun i => distCompl_pos hp hΩopen hΩc (hSsub i.2)
  have hQrad_pos : ∀ i : S, 0 < wGam p * wEps p * rad i.1 := fun i =>
    mul_pos (mul_pos (wGam_pos hp) (wEps_pos hp)) (hrad_pos i)
  let Q : S → ExactCylinder d := fun i => mkCyl i.1 (wGam p * wEps p * rad i.1) (hQrad_pos i)
  have hQset : ∀ i : S, (Q i).toSet p = cylSet p i.1 (wGam p * wEps p * rad i.1) := fun _ => rfl
  have hQmeas : ∀ i : S, MeasurableSet ((Q i).toSet p) := fun i => measurableSet_cylSet p _ _
  have hQfin : ∀ i : S, volume ((Q i).toSet p) ≠ ⊤ := fun i => volume_cylSet_ne_top p _ (hQrad_pos i)
  have hQvolpos : ∀ i : S, 0 < volume.real ((Q i).toSet p) := fun i =>
    volume_real_cylSet_pos p _ (hQrad_pos i)
  have hQsub : ∀ i : S, (Q i).toSet p ⊆ Ω := fun i => hbig_sub i.1 i.2
  -- Disjointification E_i of Omega
  let E : S → Set (SpaceTime d) := fun i =>
    (Q i).toSet p \ ⋃ (j : S) (_ : φ j < φ i), (Q j).toSet p
  have hEsub : ∀ i : S, E i ⊆ (Q i).toSet p := fun _ => sdiff_subset
  have hEsubΩ : ∀ i : S, E i ⊆ Ω := fun i => Subset.trans (hEsub i) (hQsub i)
  have hEmeas : ∀ i : S, MeasurableSet (E i) := fun i =>
    (hQmeas i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hQmeas j)
  have hEdisj : Pairwise (fun i j : S => Disjoint (E i) (E j)) := by
    intro i j hne
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hφne : φ i ≠ φ j := fun h => hne (hφ h)
    rcases lt_or_gt_of_ne hφne with hlt | hgt
    · exact hzj.2 (mem_biUnion hlt hzi.1)
    · exact hzi.2 (mem_biUnion hgt hzj.1)
  have hEunion : (⋃ i : S, E i) = Ω := by
    apply Subset.antisymm (iUnion_subset hEsubΩ)
    intro z hz
    have hex : ∃ n : ℕ, ∃ i : S, z ∈ (Q i).toSet p ∧ φ i = n := by
      obtain ⟨y, hyS, hzy⟩ := mem_iUnion₂.1 (hcov hz)
      exact ⟨φ ⟨y, hyS⟩, ⟨y, hyS⟩, hzy, rfl⟩
    obtain ⟨i0, hi0z, hi0φ⟩ := Nat.find_spec hex
    refine mem_iUnion.2 ⟨i0, hi0z, ?_⟩
    intro hmem
    obtain ⟨j, hjlt, hjz⟩ := mem_iUnion₂.1 hmem
    have hge := Nat.find_min' hex ⟨j, hjz, rfl⟩
    omega
  -- Average bound on each Q i
  have hQavg : ∀ i : S, ∫ w in (Q i).toSet p, |f w| ≤ C_avg d p * α * volume.real ((Q i).toSet p) := by
    intro i
    obtain ⟨w, hw, hrho⟩ := exists_compl_lt hp hΩopen hΩc (hSsub i.2)
    have hKpos := K_pos hp
    have hri := hrad_pos i
    have hGE := wGam_mul_wEps hp
    have hsub_w : (Q i).toSet p ⊆ cylSet p w (3 * K p * rad i.1) := by
      intro u hu
      rw [hQset, mem_cylSet_iff hp i.1 u (hQrad_pos i)] at hu
      rw [mem_cylSet_iff hp w u (by positivity)]
      have htri := rho_triangle hp w i.1 u
      rw [rho_symm p w i.1] at htri
      have hGElt : wGam p * wEps p < 1 := by rw [hGE, div_lt_one (by positivity)]; linarith [one_lt_K hp]
      have h1 : rho p i.1 w + rho p i.1 u < 3 * rad i.1 := by nlinarith [hrad_pos i]
      calc rho p w u ≤ K p * (rho p i.1 w + rho p i.1 u) := htri
        _ < K p * (3 * rad i.1) := mul_lt_mul_of_pos_left h1 hKpos
        _ = 3 * K p * rad i.1 := by ring
    have hnot : ∫ u in cylSet p w (3 * K p * rad i.1), |f u| ≤
        α * volume.real (cylSet p w (3 * K p * rad i.1)) := by
      by_contra hgt; push Not at hgt
      exact hw ⟨3 * K p * rad i.1, by positivity, hgt⟩
    have hscale : 3 * K p * rad i.1 = (6 * (K p) ^ 2) * (wGam p * wEps p * rad i.1) := by
      rw [hGE]; field_simp [hKpos.ne']; ring
    have hvol : volume.real (cylSet p w (3 * K p * rad i.1)) =
        C_avg d p * volume.real ((Q i).toSet p) := by
      rw [hscale, volume_real_cylSet_scale p w i.1 (by positivity) (hQrad_pos i)]; rfl
    calc ∫ u in (Q i).toSet p, |f u|
        ≤ ∫ u in cylSet p w (3 * K p * rad i.1), |f u| :=
          setIntegral_mono_set hf.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
            hsub_w.eventuallyLE
      _ ≤ α * volume.real (cylSet p w (3 * K p * rad i.1)) := hnot
      _ = C_avg d p * α * volume.real ((Q i).toSet p) := by rw [hvol]; ring
  -- Coefficients c i, bad functions b i, good function g
  let c : S → ℝ := fun i => (∫ w in E i, f w) / volume.real ((Q i).toSet p)
  let b : S → SpaceTime d → ℝ := fun i z =>
    (E i).indicator f z - ((Q i).toSet p).indicator (fun _ => c i) z
  let gSum : SpaceTime d → ℝ := fun z => ∑' i : S, ((Q i).toSet p).indicator (fun _ => c i) z
  let g : SpaceTime d → ℝ := fun z => Ωᶜ.indicator f z + gSum z
  have hc_le : ∀ i : S, |c i| * volume.real ((Q i).toSet p) ≤ ∫ w in E i, |f w| := by
    intro i
    simp only [c]
    rw [abs_div, abs_of_pos (hQvolpos i), div_mul_cancel₀ _ (hQvolpos i).ne']
    exact abs_integral_le_integral_abs
  have hc_bound : ∀ i : S, |c i| ≤ C_avg d p * α := by
    intro i
    have h1 : |c i| * volume.real ((Q i).toSet p) ≤ C_avg d p * α * volume.real ((Q i).toSet p) :=
      le_trans (hc_le i) (le_trans (setIntegral_mono_set hf.abs.integrableOn
        (Eventually.of_forall fun _ => abs_nonneg _) (hEsub i).eventuallyLE) (hQavg i))
    exact le_of_mul_le_mul_right h1 (hQvolpos i)
  -- Pointwise decomposition f = g + sum' b
  have hdecomp : ∀ z : SpaceTime d, f z = g z + ∑' i : S, b i z := by
    intro z
    obtain ⟨s, hs, _⟩ := hov z
    have htsum_b : ∑' i : S, b i z = ∑ i ∈ s, b i z := by
      apply tsum_eq_sum
      intro i hi
      have hnotQ : z ∉ (Q i).toSet p := fun hzQ => hi (hs i hzQ)
      have hnotE : z ∉ E i := fun hzE => hnotQ (hEsub i hzE)
      simp [b, hnotQ, hnotE]
    have htsum_g : gSum z = ∑ i ∈ s, ((Q i).toSet p).indicator (fun _ => c i) z := by
      apply tsum_eq_sum
      intro i hi
      have hnotQ : z ∉ (Q i).toSet p := fun hzQ => hi (hs i hzQ)
      simp [hnotQ]
    have hsum_E : Ωᶜ.indicator f z + ∑ i ∈ s, (E i).indicator f z = f z := by
      by_cases hz : z ∈ Ω
      · rw [indicator_of_notMem (by simpa using hz), zero_add]
        have hzU : z ∈ ⋃ i : S, E i := hEunion.symm ▸ hz
        obtain ⟨i0, hi0⟩ := mem_iUnion.1 hzU
        have hi0s : i0 ∈ s := hs i0 (hEsub i0 hi0)
        rw [Finset.sum_eq_single i0]
        · exact indicator_of_mem hi0 f
        · intro i _ hne
          exact indicator_of_notMem (Set.disjoint_left.1 (hEdisj hne.symm) hi0) f
        · intro h; exact absurd hi0s h
      · rw [indicator_of_mem (by simpa using hz)]
        have hzero : ∑ i ∈ s, (E i).indicator f z = 0 :=
          Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hz (hEsubΩ i h)) f
        rw [hzero, add_zero]
    simp only [g, htsum_b, htsum_g, b]
    rw [Finset.sum_sub_distrib]
    linarith
  -- Measurability of gSum and g
  have hgm_sum : Measurable gSum := by
    have hfinM : ∀ M : ℕ, {i : S | φ i < M}.Finite := fun M =>
      (Set.finite_lt_nat M).preimage hφ.injOn
    let gPart : ℕ → SpaceTime d → ℝ := fun M z =>
      ∑ i ∈ (hfinM M).toFinset, ((Q i).toSet p).indicator (fun _ => c i) z
    have hmeas_part : ∀ M : ℕ, Measurable (gPart M) := fun M =>
      Finset.measurable_sum _ fun i _ => measurable_const.indicator (hQmeas i)
    refine measurable_of_tendsto_metrizable hmeas_part (tendsto_pi_nhds.2 fun z => ?_)
    obtain ⟨s, hs, _⟩ := hov z
    apply tendsto_atTop_of_eventually_const (i₀ := s.sup φ + 1)
    intro M hM
    symm
    apply tsum_eq_sum
    intro i hi
    have hnotQ : z ∉ (Q i).toSet p := by
      intro hzQ
      have his : i ∈ s := hs i hzQ
      have hle : φ i ≤ s.sup φ := Finset.le_sup (f := φ) his
      have hlt : φ i < M := by omega
      exact hi ((hfinM M).mem_toFinset.2 hlt)
    simp [hnotQ]
  have hgm : AEStronglyMeasurable g volume :=
    (hf.aestronglyMeasurable.indicator hΩmeas.compl).add hgm_sum.aestronglyMeasurable
  -- L^1 bound and integrability of g
  have hglin : ∫⁻ z, ‖g z‖ₑ ≤ ∫⁻ z, ‖f z‖ₑ := by
    have hpt : ∀ z, ‖g z‖ₑ ≤ ‖Ωᶜ.indicator f z‖ₑ +
        ∑' i : S, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ := by
      intro z
      obtain ⟨s, hs, _⟩ := hov z
      have hts1 : gSum z = ∑ i ∈ s, ((Q i).toSet p).indicator (fun _ => c i) z := by
        apply tsum_eq_sum
        intro i hi
        exact indicator_of_notMem (fun hzQ => hi (hs i hzQ)) _
      have hts2 : ∑' i : S, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ =
          ∑ i ∈ s, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ := by
        apply tsum_eq_sum
        intro i hi
        have hnotQ : z ∉ (Q i).toSet p := fun hzQ => hi (hs i hzQ)
        simp [hnotQ]
      rw [hts2]
      calc ‖g z‖ₑ ≤ ‖Ωᶜ.indicator f z‖ₑ + ‖gSum z‖ₑ := enorm_add_le _ _
        _ = ‖Ωᶜ.indicator f z‖ₑ + ‖∑ i ∈ s, ((Q i).toSet p).indicator (fun _ => c i) z‖ₑ := by
            rw [hts1]
        _ ≤ ‖Ωᶜ.indicator f z‖ₑ + ∑ i ∈ s, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ :=
            add_le_add le_rfl (enorm_sum_le _ _)
    calc ∫⁻ z, ‖g z‖ₑ
        ≤ ∫⁻ z, (‖Ωᶜ.indicator f z‖ₑ + ∑' i : S, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ) :=
          lintegral_mono hpt
      _ = (∫⁻ z, ‖Ωᶜ.indicator f z‖ₑ) +
          ∫⁻ z, ∑' i : S, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ := by
          apply lintegral_add_left'
          exact (hf.aestronglyMeasurable.indicator hΩmeas.compl).enorm
      _ = (∫⁻ z in Ωᶜ, ‖f z‖ₑ) + ∑' i : S, ∫⁻ z, ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ := by
          congr 1
          · rw [← lintegral_indicator hΩmeas.compl]
            congr 1; ext z; by_cases hz : z ∈ Ωᶜ <;> simp [hz]
          · exact lintegral_tsum fun i =>
              (measurable_const.indicator (hQmeas i)).enorm.aemeasurable
      _ ≤ (∫⁻ z in Ωᶜ, ‖f z‖ₑ) + ∑' i : S, ∫⁻ z in E i, ‖f z‖ₑ := by
          apply add_le_add le_rfl
          apply ENNReal.tsum_le_tsum
          intro i
          have h1 : (fun z => ‖((Q i).toSet p).indicator (fun _ => c i) z‖ₑ) =
              ((Q i).toSet p).indicator (fun _ => ‖c i‖ₑ) := by
            ext z; by_cases hz : z ∈ (Q i).toSet p <;> simp [hz]
          rw [h1, lintegral_indicator (hQmeas i), setLIntegral_const, Real.enorm_eq_ofReal_abs,
            ← ofReal_measureReal (hQfin i), ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn]
          apply ENNReal.ofReal_le_ofReal
          simpa [Real.norm_eq_abs] using hc_le i
      _ = (∫⁻ z in Ωᶜ, ‖f z‖ₑ) + ∫⁻ z in Ω, ‖f z‖ₑ := by
          rw [← lintegral_iUnion hEmeas hEdisj, hEunion]
      _ = ∫⁻ z, ‖f z‖ₑ := by
          rw [add_comm, lintegral_add_compl _ hΩmeas]
  have hgi : Integrable g volume := ⟨hgm, lt_of_le_of_lt hglin hf.2⟩
  have hg_L1 : ∫ z, |g z| ≤ C_main d p * ∫ z, |f z| := by
    have hgn := integral_norm_eq_lintegral_enorm hgm
    have hfn := integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable
    simp only [Real.norm_eq_abs] at hgn hfn
    have hle1 : ∫ z, |g z| ≤ ∫ z, |f z| := by
      rw [hgn, hfn]; exact ENNReal.toReal_mono hf.2.ne hglin
    have h0 : 0 ≤ ∫ z, |f z| := integral_nonneg fun _ => abs_nonneg _
    nlinarith [one_le_C_main d p]
  -- L^inf a.e. bound on g
  have hg_ae : ∀ᵐ z ∂volume, |g z| ≤ C_main d p * α := by
    filter_upwards [diff_ae_Omega_compl hp (α := α) hf] with z hz
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨s, hs, hscard⟩ := hov z
      have hts : gSum z = ∑ i ∈ s, ((Q i).toSet p).indicator (fun _ => c i) z := by
        apply tsum_eq_sum
        intro i hi
        exact indicator_of_notMem (fun hzQ => hi (hs i hzQ)) _
      have hg_eq : g z = ∑ i ∈ s, ((Q i).toSet p).indicator (fun _ => c i) z := by
        simp only [g, indicator_of_notMem (show z ∉ Ωᶜ from by simpa using hzΩ), zero_add, hts]
      rw [hg_eq]
      have h1 : |∑ i ∈ s, ((Q i).toSet p).indicator (fun _ => c i) z| ≤
          ∑ i ∈ s, |((Q i).toSet p).indicator (fun _ => c i) z| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i ∈ s, |((Q i).toSet p).indicator (fun _ => c i) z| ≤
          ∑ _i ∈ s, (C_avg d p * α) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hzi : z ∈ (Q i).toSet p
        · rw [indicator_of_mem hzi]; exact hc_bound i
        · rw [indicator_of_notMem hzi, abs_zero]
          exact mul_nonneg (by unfold C_avg; have := K_pos hp; positivity) hα.le
      have h3 : (s.card : ℝ) ≤ (N_ov d p : ℝ) + 2 := by
        have : (s.card : ℝ) ≤ (N_ov d p : ℝ) := by exact_mod_cast hscard
        linarith
      have hCavg_nn : 0 ≤ C_avg d p * α :=
        mul_nonneg (by unfold C_avg; have := K_pos hp; positivity) hα.le
      have h4 : (s.card : ℝ) * (C_avg d p * α) ≤ C_main d p * α := by
        calc (s.card : ℝ) * (C_avg d p * α)
            ≤ ((N_ov d p : ℝ) + 2) * (C_avg d p * α) := mul_le_mul_of_nonneg_right h3 hCavg_nn
          _ = (((N_ov d p : ℝ) + 2) * C_avg d p) * α := by ring
          _ ≤ C_main d p * α := mul_le_mul_of_nonneg_right (Nov_Cavg_le_C_main d p) hα.le
      simp only [Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    · have hts : gSum z = 0 := by
        have : ∀ i : S, ((Q i).toSet p).indicator (fun _ => c i) z = 0 := fun i =>
          indicator_of_notMem (fun h => hzΩ (hQsub i h)) _
        simp [gSum, this]
      have hg_eq : g z = f z := by
        simp only [g, indicator_of_mem (show z ∈ Ωᶜ from hzΩ), hts, add_zero]
      rw [hg_eq]
      exact le_trans (hz hzΩ) (mul_le_mul_of_nonneg_right (C_diff_le_C_main d p) hα.le)
  -- Bad function properties
  have hb_supp : ∀ i : S, Function.support (b i) ⊆ (Q i).toSet p := by
    intro i z hz
    by_contra hnotQ
    have hnotE : z ∉ E i := fun h => hnotQ (hEsub i h)
    exact hz (by simp [b, hnotQ, hnotE])
  have hb_int : ∀ i : S, Integrable (b i) volume := fun i =>
    (hf.integrableOn.integrable_indicator (hEmeas i)).sub
      ((integrableOn_const (hQfin i)).integrable_indicator (hQmeas i))
  have hb_zero : ∀ i : S, ∫ z, b i z = 0 := by
    intro i
    change ∫ z, ((E i).indicator f z - ((Q i).toSet p).indicator (fun _ => c i) z) = 0
    rw [integral_sub (hf.integrableOn.integrable_indicator (hEmeas i))
      ((integrableOn_const (hQfin i)).integrable_indicator (hQmeas i)),
      integral_indicator (hEmeas i), integral_indicator (hQmeas i),
      setIntegral_const, smul_eq_mul]
    simp only [c]
    rw [mul_div_cancel₀ _ (hQvolpos i).ne', sub_self]
  have hb_L1_E : ∀ i : S, ∫ z, |b i z| ≤ 2 * ∫ w in E i, |f w| := by
    intro i
    have hpt : ∀ z, |b i z| ≤ |(E i).indicator f z| + |((Q i).toSet p).indicator (fun _ => c i) z| :=
      fun z => abs_sub _ _
    have hi1 : Integrable (fun z => |(E i).indicator f z|) volume :=
      (hf.integrableOn.integrable_indicator (hEmeas i)).abs
    have hi2 : Integrable (fun z => |((Q i).toSet p).indicator (fun _ => c i) z|) volume :=
      ((integrableOn_const (hQfin i)).integrable_indicator (hQmeas i)).abs
    have e1 : (fun z => |(E i).indicator f z|) = (E i).indicator (fun z => |f z|) := by
      ext z; by_cases hz : z ∈ E i <;> simp [hz]
    have e2 : (fun z => |((Q i).toSet p).indicator (fun _ => c i) z|) =
        ((Q i).toSet p).indicator (fun _ => |c i|) := by
      ext z; by_cases hz : z ∈ (Q i).toSet p <;> simp [hz]
    calc ∫ z, |b i z|
        ≤ ∫ z, (|(E i).indicator f z| + |((Q i).toSet p).indicator (fun _ => c i) z|) :=
          integral_mono (hb_int i).abs (hi1.add hi2) hpt
      _ = (∫ z, |(E i).indicator f z|) + ∫ z, |((Q i).toSet p).indicator (fun _ => c i) z| :=
          integral_add hi1 hi2
      _ = (∫ z in E i, |f z|) + volume.real ((Q i).toSet p) * |c i| := by
          rw [e1, e2, integral_indicator (hEmeas i), integral_indicator (hQmeas i),
            setIntegral_const, smul_eq_mul]
      _ ≤ 2 * ∫ z in E i, |f z| := by
          linarith [hc_le i, mul_comm (volume.real ((Q i).toSet p)) |c i|]
  have hb_L1_Q : ∀ i : S, ∫ z, |b i z| ≤ C_main d p * α * volume.real ((Q i).toSet p) := by
    intro i
    have h1 : ∫ w in E i, |f w| ≤ ∫ w in (Q i).toSet p, |f w| :=
      setIntegral_mono_set hf.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
        (hEsub i).eventuallyLE
    have h2 : 2 * C_avg d p ≤ C_main d p := by
      have hNov := Nov_Cavg_le_C_main d p
      have hCavg_nn : 0 ≤ C_avg d p := by unfold C_avg; have := K_pos hp; positivity
      have hNnn : (0 : ℝ) ≤ (N_ov d p : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : 2 * (C_avg d p * α * volume.real ((Q i).toSet p)) ≤
        C_main d p * α * volume.real ((Q i).toSet p) := by
      have : 0 ≤ α * volume.real ((Q i).toSet p) := mul_nonneg hα.le (hQvolpos i).le
      nlinarith
    linarith [hb_L1_E i, hQavg i]
  -- Summability and sum bound for L^1 norms of b i
  have hb_fin_sum : ∀ F : Finset S, ∑ i ∈ F, ∫ z, |b i z| ≤ C_main d p * ∫ z, |f z| := by
    intro F
    have h1 : ∑ i ∈ F, ∫ z, |b i z| ≤ 2 * ∑ i ∈ F, ∫ w in E i, |f w| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hb_L1_E i
    have h2 : ∑ i ∈ F, ∫ w in E i, |f w| = ∫ w in ⋃ i ∈ F, E i, |f w| :=
      (integral_biUnion_finset F (fun i _ => hEmeas i) (fun i _ j _ hne => hEdisj hne)
        (fun i _ => hf.abs.integrableOn)).symm
    have h3 : ∫ w in ⋃ i ∈ F, E i, |f w| ≤ ∫ w, |f w| :=
      setIntegral_le_integral hf.abs (Eventually.of_forall fun _ => abs_nonneg _)
    have h0 : 0 ≤ ∫ w, |f w| := integral_nonneg fun _ => abs_nonneg _
    nlinarith [two_le_C_main d p]
  have hb_summ : Summable (fun i : S => ∫ z, |b i z|) :=
    summable_of_sum_le (fun i => integral_nonneg fun _ => abs_nonneg _) hb_fin_sum
  have hb_tsum : ∑' i : S, ∫ z, |b i z| ≤ C_main d p * ∫ z, |f z| :=
    hb_summ.tsum_le_of_sum_le hb_fin_sum
  -- Summability and measure sum bound on exact cylinders Q i
  have hQ_fin_sum : ∀ F : Finset S,
      ∑ i ∈ F, volume.real ((Q i).toSet p) ≤ (C_main d p / α) * ∫ z, |f z| := by
    intro F
    have hscale : ∀ i : S, volume.real ((Q i).toSet p) =
        (wGam p) ^ ((d : ℝ) + p) * volume.real (cylSet p i.1 (wEps p * rad i.1)) := by
      intro i
      rw [hQset, mul_assoc, volume_real_cylSet_scale p i.1 i.1 (wGam_pos hp)
        (mul_pos (wEps_pos hp) (hrad_pos i))]
    have hsmall_sub : ∀ i ∈ F, cylSet p i.1 (wEps p * rad i.1) ⊆ Ω := by
      intro i _
      have hG1 : 1 ≤ wGam p := by
        unfold wGam; have := one_lt_K hp; nlinarith
      have hle : wEps p * rad i.1 ≤ wGam p * wEps p * rad i.1 := by
        have : 0 < wEps p * rad i.1 := mul_pos (wEps_pos hp) (hrad_pos i)
        nlinarith
      exact Subset.trans (cylSet_mono hp i.1 (mul_pos (wEps_pos hp) (hrad_pos i)) hle) (hQsub i)
    have hFdisj : (F : Set S).PairwiseDisjoint (fun i => cylSet p i.1 (wEps p * rad i.1)) := by
      intro i _ j _ hne
      exact hSdisj i.2 j.2 (fun h => hne (Subtype.ext h))
    have hsum_small : ∑ i ∈ F, volume.real (cylSet p i.1 (wEps p * rad i.1)) ≤
        (Lam p) ^ ((d : ℝ) + p) / α * ∫ w, |f w| := by
      have h1 : volume (⋃ i ∈ F, cylSet p i.1 (wEps p * rad i.1)) ≤ volume Ω :=
        measure_mono (Set.iUnion₂_subset hsmall_sub)
      rw [measure_biUnion_finset hFdisj (fun i _ => measurableSet_cylSet p i.1 _)] at h1
      have h2 := le_trans h1 hΩvol
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rw [ENNReal.toReal_sum (fun i _ => volume_cylSet_ne_top p i.1 (mul_pos (wEps_pos hp) (hrad_pos i))),
        ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Real.rpow_nonneg (Lam_pos p).le _) hα.le)
          (integral_nonneg fun _ => abs_nonneg _))] at h3
      exact h3
    calc ∑ i ∈ F, volume.real ((Q i).toSet p)
        = (wGam p) ^ ((d : ℝ) + p) * ∑ i ∈ F, volume.real (cylSet p i.1 (wEps p * rad i.1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hscale i
      _ ≤ (wGam p) ^ ((d : ℝ) + p) * ((Lam p) ^ ((d : ℝ) + p) / α * ∫ w, |f w|) :=
          mul_le_mul_of_nonneg_left hsum_small (Real.rpow_nonneg (wGam_pos hp).le _)
      _ = ((wGam p * Lam p) ^ ((d : ℝ) + p) / α) * ∫ w, |f w| := by
          rw [Real.mul_rpow (wGam_pos hp).le (Lam_pos p).le]; ring
      _ ≤ (C_main d p / α) * ∫ w, |f w| := by
          apply mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (measure_const_le_C_main d p) hα.le)
            (integral_nonneg fun _ => abs_nonneg _)
  have hQ_summ : Summable (fun i : S => volume.real ((Q i).toSet p)) :=
    summable_of_sum_le (fun i => (hQvolpos i).le) hQ_fin_sum
  have hQ_tsum : ∑' i : S, volume.real ((Q i).toSet p) ≤ (C_main d p / α) * ∫ z, |f z| :=
    hQ_summ.tsum_le_of_sum_le hQ_fin_sum
  exact ⟨S, inferInstance, Q, g, b, hov, hdecomp, hgi, hg_ae, hg_L1,
    hb_supp, hb_int, hb_zero, hb_L1_Q, ⟨hb_summ, hb_tsum⟩, ⟨hQ_summ, hQ_tsum⟩⟩

end OMA.P_mo_430370_c3

theorem OMA.solution : type_of% @OMA.S_mo_430370_c3.main := OMA.P_mo_430370_c3.solves
