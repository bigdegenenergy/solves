import OMAStatements.S_mo_250671_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_250671_c2
open Polynomial Filter
open scoped Topology

namespace OMA.P_mo_250671_c2

private lemma coeff_poly {n : ℕ} (a : Fin (n + 1) → ℕ) (j : ℕ) :
    (poly a).coeff j = if h : j < n + 1 then (a ⟨j, h⟩ : ℤ) else 0 := by
  classical
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hi
      simp [Fin.ext_iff] at hi
      simp [Ne.symm hi]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : j ≠ i.val := by omega
    simp [this]

private lemma natDegree_poly_eq {n : ℕ} (a : Fin (n + 1) → ℕ) (hn : a (Fin.last n) ≠ 0) :
    (poly a).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_poly, dif_neg (by omega)]
  · rw [coeff_poly, dif_pos (by omega)]
    exact_mod_cast hn

private lemma sylvesterDeriv_reindex_apply {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hn : 1 ≤ n) (hf : f.natDegree = n) (i j : Fin (n - 1 + n)) :
    (f.sylvesterDeriv.reindex (finCongr (by rw [hf])) (finCongr (by rw [hf]))) i j =
      if i.val = 2 * n - 2 then
        if j.val = n - 2 then 1 else if j.val = 2 * n - 2 then (n : R) else 0
      else if j.val < n - 1 then
        if j.val ≤ i.val ∧ i.val ≤ j.val + n then f.coeff (i.val - j.val) else 0
      else
        if j.val - (n - 1) ≤ i.val ∧ i.val ≤ j.val - (n - 1) + (n - 1) then
          f.derivative.coeff (i.val - (j.val - (n - 1)))
        else 0 := by
  have hf0 : f.natDegree ≠ 0 := by omega
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
  rw [Polynomial.sylvesterDeriv, dif_neg hf0, Matrix.updateRow_apply]
  by_cases hi : i.val = 2 * n - 2
  · rw [if_pos (Fin.ext (by simp [hf, hi])), if_pos hi]
    simp only [Fin.val_cast, hf]
  · rw [if_neg (by intro h; apply hi; have := congr_arg Fin.val h; simp [hf] at this; exact this),
        if_neg hi]
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
    by_cases hj : j.val < n - 1
    · rw [dif_pos (by simp [hf, hj]), if_pos hj]
      simp only [Set.mem_Icc, Fin.val_cast, Fin.val_castLT, hf]
    · rw [dif_neg (by simp [hf, hj]), if_neg hj]
      simp only [Set.mem_Icc, Fin.val_cast, Fin.val_subNat, hf, eq_rec_constant]

private lemma discr_congr_zmod {R : Type*} [CommRing R] (φ : ℤ →+* R) {n : ℕ} (hn : 1 ≤ n)
    {f g : ℤ[X]} (hf : f.natDegree = n) (hg : g.natDegree = n)
    (hcoeff : ∀ t : ℕ, φ (f.coeff t) = φ (g.coeff t)) :
    φ f.discr = φ g.discr := by
  let ef : Fin (f.natDegree - 1 + f.natDegree) ≃ Fin (n - 1 + n) := finCongr (by rw [hf])
  let eg : Fin (g.natDegree - 1 + g.natDegree) ≃ Fin (n - 1 + n) := finCongr (by rw [hg])
  rw [Polynomial.discr, Polynomial.discr, map_mul, map_mul]
  have hsign : φ ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2)) =
      φ ((-1) ^ (g.natDegree * (g.natDegree - 1) / 2)) := by rw [hf, hg]
  rw [hsign]
  congr 1
  rw [← Matrix.det_reindex_self ef, ← Matrix.det_reindex_self eg,
      RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  change φ ((f.sylvesterDeriv.reindex (finCongr (by rw [hf])) (finCongr (by rw [hf]))) i j) =
    φ ((g.sylvesterDeriv.reindex (finCongr (by rw [hg])) (finCongr (by rw [hg]))) i j)
  rw [sylvesterDeriv_reindex_apply hn hf, sylvesterDeriv_reindex_apply hn hg]
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp
  · simp
  · simp
  · exact hcoeff _
  · simp
  · simp only [Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one, hcoeff]
  · simp

private lemma discr_map_eq {R : Type*} [CommRing R] (φ : ℤ →+* R) {n : ℕ} (hn : 1 ≤ n)
    {f : ℤ[X]} (hf : f.natDegree = n) (hfm : (f.map φ).natDegree = n) :
    φ f.discr = (f.map φ).discr := by
  let ef : Fin (f.natDegree - 1 + f.natDegree) ≃ Fin (n - 1 + n) := finCongr (by rw [hf])
  let em : Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃ Fin (n - 1 + n) :=
    finCongr (by rw [hfm])
  rw [Polynomial.discr, Polynomial.discr, map_mul]
  have hsign : φ ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2)) =
      (-1) ^ ((f.map φ).natDegree * ((f.map φ).natDegree - 1) / 2) := by
    rw [hf, hfm, map_pow, map_neg, map_one]
  rw [hsign]
  congr 1
  rw [← Matrix.det_reindex_self ef, ← Matrix.det_reindex_self em, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  change φ ((f.sylvesterDeriv.reindex (finCongr (by rw [hf])) (finCongr (by rw [hf]))) i j) =
    ((f.map φ).sylvesterDeriv.reindex (finCongr (by rw [hfm])) (finCongr (by rw [hfm]))) i j
  rw [sylvesterDeriv_reindex_apply hn hf, sylvesterDeriv_reindex_apply hn hfm]
  split_ifs <;> simp [Polynomial.coeff_derivative, Polynomial.coeff_map]

private lemma discr_congr_poly_mod {n m : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → ℕ} (ha : a (Fin.last n) ≠ 0) (hb : b (Fin.last n) ≠ 0)
    (hmod : ∀ i, a i % m = b i % m) :
    ((poly a).discr : ZMod m) = ((poly b).discr : ZMod m) := by
  apply discr_congr_zmod (Int.castRingHom (ZMod m)) hn
    (natDegree_poly_eq a ha) (natDegree_poly_eq b hb)
  intro t
  rw [coeff_poly, coeff_poly]
  split_ifs with ht
  · simp only [Int.coe_castRingHom, Int.cast_natCast]
    have h := hmod ⟨t, ht⟩
    rw [ZMod.natCast_eq_natCast_iff]
    exact h
  · simp

private lemma dvd_discr_iff_of_mod {n m : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → ℕ} (ha : a (Fin.last n) ≠ 0) (hb : b (Fin.last n) ≠ 0)
    (hmod : ∀ i, a i % m = b i % m) :
    (m : ℤ) ∣ (poly a).discr ↔ (m : ℤ) ∣ (poly b).discr := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      discr_congr_poly_mod hn ha hb hmod]

private lemma exactOrder_iff_of_mod {n k : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → ℕ} (ha : a (Fin.last n) ≠ 0) (hb : b (Fin.last n) ≠ 0)
    (hmod : ∀ i, a i % 2 ^ (k + 1) = b i % 2 ^ (k + 1)) :
    exactOrder k (poly a).discr ↔ exactOrder k (poly b).discr := by
  have hmod_k : ∀ i, a i % 2 ^ k = b i % 2 ^ k := by
    intro i
    have hd : 2 ^ k ∣ 2 ^ (k + 1) := pow_dvd_pow 2 (Nat.le_succ k)
    calc a i % 2 ^ k = (a i % 2 ^ (k + 1)) % 2 ^ k := (Nat.mod_mod_of_dvd _ hd).symm
      _ = (b i % 2 ^ (k + 1)) % 2 ^ k := by rw [hmod i]
      _ = b i % 2 ^ k := Nat.mod_mod_of_dvd _ hd
  have h1 : (2 : ℤ) ^ k ∣ (poly a).discr ↔ (2 : ℤ) ^ k ∣ (poly b).discr := by
    simpa [Nat.cast_pow] using dvd_discr_iff_of_mod hn ha hb hmod_k
  have h2 : (2 : ℤ) ^ (k + 1) ∣ (poly a).discr ↔ (2 : ℤ) ^ (k + 1) ∣ (poly b).discr := by
    simpa [Nat.cast_pow] using dvd_discr_iff_of_mod hn ha hb hmod
  exact and_congr h1 (not_congr h2)

private lemma mem_box_pos {n B : ℕ} {a : Fin (n + 1) → ℕ} (ha : a ∈ box n B) :
    ∀ i, 0 < a i := by
  intro i
  exact (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ha i)).1

private lemma population_mul_eq {n m t : ℕ} (hm : 0 < m)
    (P : (Fin (n + 1) → ℕ) → Prop)
    (hper : ∀ a b, (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i % m = b i % m) → (P a ↔ P b)) :
    population P (t * m) = t ^ (n + 1) * population P m := by
  classical
  simp only [population]
  let S : Finset ((Fin (n + 1) → Fin t) × (Fin (n + 1) → ℕ)) :=
    Finset.univ ×ˢ ((box n m).filter P)
  have hScard : S.card = t ^ (n + 1) * ((box n m).filter P).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
  rw [← hScard]
  symm
  refine Finset.card_bij (fun p _ i => (p.1 i).val * m + p.2 i) ?_ ?_ ?_
  · rintro ⟨q, r⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    obtain ⟨hrbox, hPr⟩ := hp
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Ioc.mpr ?_, ?_⟩
    · have hri := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hrbox i)
      have hqi : (q i).val + 1 ≤ t := (q i).isLt
      dsimp only
      constructor
      · omega
      · calc (q i).val * m + r i ≤ (q i).val * m + m := Nat.add_le_add_left hri.2 _
          _ = ((q i).val + 1) * m := by ring
          _ ≤ t * m := Nat.mul_le_mul_right m hqi
    · refine (hper _ r ?_ (mem_box_pos hrbox) ?_).mpr hPr
      · intro i
        have hri := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hrbox i)
        dsimp only; omega
      · intro i
        dsimp only
        rw [Nat.mul_add_mod_self_right]
  · rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp₁ hp₂
    have hi : ∀ i, (q₁ i).val = (q₂ i).val ∧ r₁ i = r₂ i := by
      intro i
      have h : (q₁ i).val * m + r₁ i = (q₂ i).val * m + r₂ i := congr_fun heq i
      have h1 := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hp₁.1 i)
      have h2 := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hp₂.1 i)
      have hsub : (q₁ i).val * m + (r₁ i - 1) = (q₂ i).val * m + (r₂ i - 1) := by omega
      have hmod1 : r₁ i - 1 < m := by omega
      have hmod2 : r₂ i - 1 < m := by omega
      have hdiv : (q₁ i).val = (q₂ i).val := by
        have := congr_arg (· / m) hsub
        rw [mul_comm (q₁ i).val m, mul_comm (q₂ i).val m,
            Nat.mul_add_div hm, Nat.mul_add_div hm,
            Nat.div_eq_of_lt hmod1, Nat.div_eq_of_lt hmod2] at this
        simpa using this
      have hrem : r₁ i = r₂ i := by
        rw [hdiv] at h
        omega
      exact ⟨hdiv, hrem⟩
    ext i
    · exact (hi i).1
    · exact (hi i).2
  · intro a ha
    obtain ⟨habox, hPa⟩ := Finset.mem_filter.mp ha
    have hpos := mem_box_pos habox
    have hbound : ∀ i, a i ≤ t * m := fun i =>
      (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp habox i)).2
    let q : Fin (n + 1) → Fin t := fun i => ⟨(a i - 1) / m, by
      apply Nat.div_lt_of_lt_mul
      have := hpos i; have := hbound i; rw [mul_comm m t]; omega⟩
    let r : Fin (n + 1) → ℕ := fun i => (a i - 1) % m + 1
    have hqr : ∀ i, (q i).val * m + r i = a i := by
      intro i
      have hdm := Nat.div_add_mod (a i - 1) m
      rw [mul_comm m] at hdm
      have := hpos i
      dsimp only [q, r]
      omega
    have hrbox : r ∈ box n m := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ioc.mpr ?_
      have := Nat.mod_lt (a i - 1) hm
      dsimp only [r]
      omega
    have hmod : ∀ i, ((q i).val * m + r i) % m = r i % m := fun i =>
      Nat.mul_add_mod_self_right _ _ _
    have hPr : P r := (hper a r hpos (mem_box_pos hrbox) (fun i => by
      rw [← hqr i, hmod i])).mp hPa
    refine ⟨(q, r), ?_, funext hqr⟩
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨hrbox, hPr⟩

private lemma population_mono {n : ℕ} (P : (Fin (n + 1) → ℕ) → Prop) {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    population P B₁ ≤ population P B₂ := by
  classical
  simp only [population]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, h2⟩
  have hi := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp h1 i)
  exact Finset.mem_Ioc.mpr ⟨hi.1, hi.2.trans h⟩

private lemma tendsto_periodic_density {n m : ℕ} (hm : 0 < m)
    (P : (Fin (n + 1) → ℕ) → Prop)
    (hper : ∀ a b, (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i % m = b i % m) → (P a ↔ P b)) :
    Tendsto (fun B : ℕ => (population P B : ℝ) / (B : ℝ) ^ (n + 1)) atTop
      (𝓝 ((population P m : ℝ) / (m : ℝ) ^ (n + 1))) := by
  set p : ℝ := (population P m : ℝ) / (m : ℝ) ^ (n + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp_nonneg : 0 ≤ p := by positivity
  let lo : ℕ → ℝ := fun B => (1 - (m : ℝ) / (B : ℝ)) ^ (n + 1) * p
  let hi : ℕ → ℝ := fun B => (1 + (m : ℝ) / (B : ℝ)) ^ (n + 1) * p
  have hzero : Tendsto (fun B : ℕ => (m : ℝ) / (B : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto lo atTop (𝓝 p) := by
    have h1 : Tendsto (fun B : ℕ => (1 - (m : ℝ) / (B : ℝ)) ^ (n + 1) * p) atTop
        (𝓝 ((1 - 0) ^ (n + 1) * p)) :=
      ((tendsto_const_nhds.sub hzero).pow (n + 1)).mul_const p
    simpa [lo] using h1
  have hhi : Tendsto hi atTop (𝓝 p) := by
    have h1 : Tendsto (fun B : ℕ => (1 + (m : ℝ) / (B : ℝ)) ^ (n + 1) * p) atTop
        (𝓝 ((1 + 0) ^ (n + 1) * p)) :=
      ((tendsto_const_nhds.add hzero).pow (n + 1)).mul_const p
    simpa [hi] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop m] with B hBm
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (hm.trans_le hBm)
    set q := B / m
    have hqm_le : q * m ≤ B := Nat.div_mul_le_self B m
    have hB_le_qm : B - m ≤ q * m := by
      have hdm := Nat.div_add_mod B m
      have hlt := Nat.mod_lt B hm
      rw [mul_comm m] at hdm
      dsimp only [q]; omega
    have hpop : (q : ℝ) ^ (n + 1) * (population P m : ℝ) ≤ (population P B : ℝ) := by
      have h1 := population_mul_eq hm P hper (t := q)
      have h2 := population_mono P hqm_le
      exact_mod_cast h1 ▸ h2
    have hratio : 1 - (m : ℝ) / (B : ℝ) ≤ ((q * m : ℕ) : ℝ) / (B : ℝ) := by
      rw [one_sub_div hB_pos.ne']
      rw [div_le_div_iff_of_pos_right hB_pos]
      have : ((B - m : ℕ) : ℝ) ≤ ((q * m : ℕ) : ℝ) := by exact_mod_cast hB_le_qm
      rw [Nat.cast_sub hBm] at this
      linarith
    have hnonneg : 0 ≤ 1 - (m : ℝ) / (B : ℝ) := by
      have : (m : ℝ) / (B : ℝ) ≤ 1 := (div_le_one hB_pos).mpr (by exact_mod_cast hBm)
      linarith
    have hpow := pow_le_pow_left₀ hnonneg hratio (n + 1)
    calc lo B = (1 - (m : ℝ) / (B : ℝ)) ^ (n + 1) * p := rfl
      _ ≤ (((q * m : ℕ) : ℝ) / (B : ℝ)) ^ (n + 1) * p :=
        mul_le_mul_of_nonneg_right hpow hp_nonneg
      _ = ((q : ℝ) ^ (n + 1) * (population P m : ℝ)) / (B : ℝ) ^ (n + 1) := by
        simp only [p, Nat.cast_mul, div_pow, mul_pow]
        field_simp
      _ ≤ (population P B : ℝ) / (B : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right hpop (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop m] with B hBm
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (hm.trans_le hBm)
    set q := B / m
    have hB_le : B ≤ (q + 1) * m := by
      have := Nat.div_add_mod B m
      have := Nat.mod_lt B hm
      dsimp only [q]; nlinarith
    have hqm_le_Bm : (q + 1) * m ≤ B + m := by
      have := Nat.div_mul_le_self B m
      dsimp only [q]; nlinarith
    have hpop : (population P B : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (n + 1) * (population P m : ℝ) := by
      have h1 := population_mul_eq hm P hper (t := q + 1)
      have h2 := population_mono P hB_le
      exact_mod_cast h1 ▸ h2
    have hratio : (((q + 1) * m : ℕ) : ℝ) / (B : ℝ) ≤ 1 + (m : ℝ) / (B : ℝ) := by
      rw [one_add_div hB_pos.ne']
      rw [div_le_div_iff_of_pos_right hB_pos]
      exact_mod_cast hqm_le_Bm
    have hpow := pow_le_pow_left₀ (by positivity) hratio (n + 1)
    calc (population P B : ℝ) / (B : ℝ) ^ (n + 1)
        ≤ (((q + 1 : ℕ) : ℝ) ^ (n + 1) * (population P m : ℝ)) / (B : ℝ) ^ (n + 1) :=
          div_le_div_of_nonneg_right hpop (by positivity)
      _ = ((((q + 1) * m : ℕ) : ℝ) / (B : ℝ)) ^ (n + 1) * p := by
          simp only [p, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_pow, mul_pow]
          field_simp
      _ ≤ (1 + (m : ℝ) / (B : ℝ)) ^ (n + 1) * p :=
          mul_le_mul_of_nonneg_right hpow hp_nonneg
      _ = hi B := rfl

private lemma discr_scale_eq {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    {a b : Fin (n + 1) → ℕ} (hb : b (Fin.last n) ≠ 0)
    (hscale : ∀ i : Fin (n + 1), a i = s ^ (n - i.val) * b i) :
    (poly a).discr = (s : ℤ) ^ (n * (n - 1)) * (poly b).discr := by
  have ha : a (Fin.last n) ≠ 0 := by
    rw [hscale (Fin.last n)]
    simpa [Fin.last] using hb
  have hda : (poly a).natDegree = n := natDegree_poly_eq a ha
  have hdb : (poly b).natDegree = n := natDegree_poly_eq b hb
  have hcoeff_a : ∀ t : ℕ, (poly a).coeff t = (s : ℤ) ^ (n - t) * (poly b).coeff t := by
    intro t
    rw [coeff_poly, coeff_poly]
    split_ifs with ht
    · rw [hscale ⟨t, ht⟩]
      push_cast
      rfl
    · simp
  have hderiv_a : ∀ t : ℕ,
      (poly a).derivative.coeff t = (s : ℤ) ^ (n - 1 - t) * (poly b).derivative.coeff t := by
    intro t
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, hcoeff_a (t + 1)]
    have : n - (t + 1) = n - 1 - t := by omega
    rw [this]
    ring
  let ea : Fin ((poly a).natDegree - 1 + (poly a).natDegree) ≃ Fin (n - 1 + n) :=
    finCongr (by rw [hda])
  let eb : Fin ((poly b).natDegree - 1 + (poly b).natDegree) ≃ Fin (n - 1 + n) :=
    finCongr (by rw [hdb])
  let Ma := (poly a).sylvesterDeriv.reindex ea ea
  let Mb := (poly b).sylvesterDeriv.reindex eb eb
  let r : Fin (n - 1 + n) → ℤ := fun i => (s : ℤ) ^ (2 * n - 2 - i.val)
  let c : Fin (n - 1 + n) → ℤ := fun j =>
    if j.val < n - 1 then (s : ℤ) ^ (j.val + 1) else (s : ℤ) ^ (j.val - (n - 1))
  have hmat : Matrix.diagonal r * Mb * Matrix.diagonal c = ((s : ℤ) ^ (n - 1)) • Ma := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    change r i * ((poly b).sylvesterDeriv.reindex (finCongr (by rw [hdb])) (finCongr (by rw [hdb]))) i j * c j =
      (s : ℤ) ^ (n - 1) *
        ((poly a).sylvesterDeriv.reindex (finCongr (by rw [hda])) (finCongr (by rw [hda]))) i j
    rw [sylvesterDeriv_reindex_apply (by omega) hdb, sylvesterDeriv_reindex_apply (by omega) hda]
    by_cases h1 : i.val = 2 * n - 2
    · simp only [h1, ↓reduceIte]
      have hr : r i = 1 := by simp [r, h1]
      rw [hr, one_mul]
      by_cases h2 : j.val = n - 2
      · simp only [h2, ↓reduceIte]
        have hc : c j = (s : ℤ) ^ (n - 1) := by
          dsimp only [c]; rw [if_pos (by omega)]; congr 1; omega
        rw [hc]; ring
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.val = 2 * n - 2
        · simp only [h3, ↓reduceIte]
          have hc : c j = (s : ℤ) ^ (n - 1) := by
            dsimp only [c]; rw [if_neg (by omega)]; congr 1; omega
          rw [hc]; ring
        · simp only [h3, ↓reduceIte]; ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val < n - 1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.val ≤ i.val ∧ i.val ≤ j.val + n
        · simp only [h3, and_self, ↓reduceIte, hcoeff_a]
          have hi_lt : i.val < n - 1 + n := i.isLt
          have hc : c j = (s : ℤ) ^ (j.val + 1) := by dsimp only [c]; rw [if_pos h2]
          have hexp : (2 * n - 2 - i.val) + (j.val + 1) = (n - 1) + (n - (i.val - j.val)) := by omega
          rw [hc]; dsimp only [r]
          calc (s : ℤ) ^ (2 * n - 2 - i.val) * (poly b).coeff (i.val - j.val) *
                (s : ℤ) ^ (j.val + 1)
              = (s : ℤ) ^ ((2 * n - 2 - i.val) + (j.val + 1)) * (poly b).coeff (i.val - j.val) := by
                rw [pow_add]; ring
            _ = (s : ℤ) ^ ((n - 1) + (n - (i.val - j.val))) * (poly b).coeff (i.val - j.val) := by
                rw [hexp]
            _ = (s : ℤ) ^ (n - 1) * ((s : ℤ) ^ (n - (i.val - j.val)) *
                (poly b).coeff (i.val - j.val)) := by rw [pow_add]; ring
        · simp only [h3, ↓reduceIte]; ring
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.val - (n - 1) ≤ i.val ∧ i.val ≤ j.val - (n - 1) + (n - 1)
        · simp only [h3, and_self, ↓reduceIte, hderiv_a]
          have hi_lt : i.val < n - 1 + n := i.isLt
          have hc : c j = (s : ℤ) ^ (j.val - (n - 1)) := by dsimp only [c]; rw [if_neg h2]
          have hexp : (2 * n - 2 - i.val) + (j.val - (n - 1)) =
              (n - 1) + (n - 1 - (i.val - (j.val - (n - 1)))) := by omega
          rw [hc]; dsimp only [r]
          calc (s : ℤ) ^ (2 * n - 2 - i.val) * (poly b).derivative.coeff (i.val - (j.val - (n - 1))) *
                (s : ℤ) ^ (j.val - (n - 1))
              = (s : ℤ) ^ ((2 * n - 2 - i.val) + (j.val - (n - 1))) *
                (poly b).derivative.coeff (i.val - (j.val - (n - 1))) := by rw [pow_add]; ring
            _ = (s : ℤ) ^ ((n - 1) + (n - 1 - (i.val - (j.val - (n - 1))))) *
                (poly b).derivative.coeff (i.val - (j.val - (n - 1))) := by rw [hexp]
            _ = (s : ℤ) ^ (n - 1) * ((s : ℤ) ^ (n - 1 - (i.val - (j.val - (n - 1)))) *
                (poly b).derivative.coeff (i.val - (j.val - (n - 1)))) := by rw [pow_add]; ring
        · simp only [h3, ↓reduceIte]; ring
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_smul, Fintype.card_fin] at hdet
  have hprod_r : ∏ i : Fin (n - 1 + n), r i =
      (s : ℤ) ^ (∑ i : Fin (n - 1 + n), (2 * n - 2 - i.val)) := by
    simp [r, Finset.prod_pow_eq_pow_sum]
  have hprod_c : ∏ j : Fin (n - 1 + n), c j =
      (s : ℤ) ^ (∑ j : Fin (n - 1 + n),
        (if j.val < n - 1 then j.val + 1 else j.val - (n - 1))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [c]; split_ifs <;> rfl
  have hsum_r : ∑ i : Fin (n - 1 + n), (2 * n - 2 - i.val) = (n - 1) * (n - 1 + n) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => 2 * n - 2 - x)]
    have h1 : ∀ x ∈ Finset.range (n - 1 + n), 2 * n - 2 - x = (2 * n - 2) - x := fun _ _ => rfl
    have h2 : ∑ x ∈ Finset.range (n - 1 + n), (2 * n - 2 - x) =
        ∑ x ∈ Finset.range (n - 1 + n), x := by
      have := Finset.sum_range_reflect (fun x => x) (n - 1 + n)
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      omega
    rw [h2, Finset.sum_range_id]
    have hev : (n - 1 + n) * (n - 1 + n - 1) = 2 * ((n - 1) * (n - 1 + n)) := by
      have : n - 1 + n - 1 = 2 * (n - 1) := by omega
      rw [this]; ring
    omega
  have hsum_c : ∑ j : Fin (n - 1 + n),
      (if j.val < n - 1 then j.val + 1 else j.val - (n - 1)) = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => if x < n - 1 then x + 1 else x - (n - 1))]
    rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range (n - 1),
        (if x < n - 1 then x + 1 else x - (n - 1)) = ∑ x ∈ Finset.range (n - 1), (x + 1) :=
      Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)
    have h2 : ∑ x ∈ Finset.range n,
        (if n - 1 + x < n - 1 then n - 1 + x + 1 else n - 1 + x - (n - 1)) =
        ∑ x ∈ Finset.range n, x :=
      Finset.sum_congr rfl fun x _ => by
        rw [if_neg (by omega)]; omega
    rw [h1, h2]
    have h3 : ∑ x ∈ Finset.range (n - 1), (x + 1) = ∑ x ∈ Finset.range n, x := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, Finset.sum_range_succ']
      simp
    rw [h3, ← two_mul, Finset.sum_range_id]
    have h4 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    omega
  rw [hprod_r, hprod_c, hsum_r, hsum_c] at hdet
  have hs_ne : ((s : ℤ) ^ ((n - 1) * (n - 1 + n))) ≠ 0 := by
    positivity
  have hdet_eq : (s : ℤ) ^ (n * (n - 1)) * Mb.det = Ma.det := by
    apply mul_left_cancel₀ hs_ne
    calc (s : ℤ) ^ ((n - 1) * (n - 1 + n)) * ((s : ℤ) ^ (n * (n - 1)) * Mb.det)
        = (s : ℤ) ^ ((n - 1) * (n - 1 + n)) * Mb.det * (s : ℤ) ^ (n * (n - 1)) := by ring
      _ = ((s : ℤ) ^ (n - 1)) ^ (n - 1 + n) * Ma.det := hdet
      _ = (s : ℤ) ^ ((n - 1) * (n - 1 + n)) * Ma.det := by rw [pow_mul]
  have hdet_a : (poly a).sylvesterDeriv.det = Ma.det := (Matrix.det_reindex_self ea _).symm
  have hdet_b : (poly b).sylvesterDeriv.det = Mb.det := (Matrix.det_reindex_self eb _).symm
  rw [Polynomial.discr, Polynomial.discr, hdet_a, hdet_b, hda, hdb, ← hdet_eq]
  ring

private def witnessCoeff (n : ℕ) (i : Fin (n + 1)) : ℕ :=
  if Odd n then
    if i.val = 0 ∨ i.val = n then 1 else 0
  else
    if i.val = 0 ∨ i.val = 1 ∨ i.val = n then 1 else 0

private lemma witnessCoeff_last (n : ℕ) : witnessCoeff n (Fin.last n) = 1 := by
  simp [witnessCoeff, Fin.last]

private lemma witness_discr_odd {n : ℕ} (hn : 2 ≤ n) :
    ((poly (witnessCoeff n)).discr : ZMod 2) ≠ 0 := by
  let f : ℤ[X] := poly (witnessCoeff n)
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hfdeg : f.natDegree = n := by
    apply natDegree_poly_eq
    rw [witnessCoeff_last]; norm_num
  let g : (ZMod 2)[X] := f.map φ
  have hg_eq : g = if Odd n then X ^ n + 1 else X ^ n + X + 1 := by
    ext j
    rw [Polynomial.coeff_map, coeff_poly]
    by_cases hodd : Odd n
    · rw [if_pos hodd, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      by_cases hj : j < n + 1
      · rw [dif_pos hj]
        simp only [φ, Int.coe_castRingHom, witnessCoeff, if_pos hodd]
        by_cases hj0 : j = 0 <;> by_cases hjn : j = n <;> simp_all
      · rw [dif_neg hj]
        have hj0 : j ≠ 0 := by omega
        have hjn : j ≠ n := by omega
        simp [φ, hj0, hjn]
    · rw [if_neg hodd, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_one]
      by_cases hj : j < n + 1
      · rw [dif_pos hj]
        simp only [φ, Int.coe_castRingHom, witnessCoeff, if_neg hodd]
        by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> by_cases hjn : j = n <;>
          simp_all <;> omega
      · rw [dif_neg hj]
        have hj0 : j ≠ 0 := by omega
        have hj1 : j ≠ 1 := by omega
        have hjn : j ≠ n := by omega
        simp [φ, hj0, hjn, Ne.symm hj1]
  have hgm_deg : g.natDegree = n := by
    rw [hg_eq]
    split_ifs with hodd
    · compute_degree!
      simp [show n ≠ 0 by omega]
    · compute_degree!
      · simp [show n ≠ 0 by omega, show 1 ≠ n by omega]
      · omega
  have hgm_lc : g.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hgm_deg, hg_eq]
    split_ifs with hodd
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp [show ¬ n = 0 by omega]
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_one]
      simp [show ¬ n = 0 by omega, show ¬ 1 = n by omega]
  have hmap := discr_map_eq φ (by omega) hfdeg hgm_deg
  show φ f.discr ≠ 0
  rw [hmap]
  have hg_deg_pos : 0 < g.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hgm_deg; simp at hgm_deg; omega),
        hgm_deg]
    exact_mod_cast (by omega : 0 < n)
  have hres := Polynomial.resultant_deriv hg_deg_pos
  rw [hgm_deg, hgm_lc, mul_one] at hres
  suffices h : Polynomial.resultant g g.derivative n (n - 1) = 1 by
    intro h0
    rw [h0, mul_zero] at hres
    rw [hres] at h
    exact zero_ne_one h
  have h2zero : (2 : ZMod 2) = 0 := by decide
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  by_cases hodd : Odd n
  · have hg' : g = X ^ n + 1 := by rw [hg_eq, if_pos hodd]
    have hderiv : g.derivative = (X - Polynomial.C (0 : ZMod 2)) ^ (n - 1) := by
      rw [hg', Polynomial.derivative_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_one, add_zero, map_zero, sub_zero]
      have hn1 : (n : ZMod 2) = 1 := by
        obtain ⟨k, rfl⟩ := hodd
        push_cast
        rw [h2zero]
        ring
      rw [hn1, map_one, one_mul]
    rw [hderiv, Polynomial.resultant_X_sub_C_pow_right]
    · rw [hg', Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, zero_pow (by omega), zero_add, one_pow, mul_one, hneg1, one_pow]
    · rw [hg']; compute_degree!
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hg' : g = X ^ n + X + 1 := by rw [hg_eq, if_neg hodd]
    have hderiv : g.derivative = 1 := by
      rw [hg', Polynomial.derivative_add, Polynomial.derivative_add,
          Polynomial.derivative_X_pow, Polynomial.derivative_X,
          Polynomial.derivative_one, add_zero]
      have hn0 : (n : ZMod 2) = 0 := by
        obtain ⟨k, rfl⟩ := heven
        push_cast
        rw [← two_mul, h2zero, zero_mul]
      rw [hn0, map_zero, zero_mul, zero_add]
    rw [hderiv, Polynomial.resultant_one_right, ← hgm_deg, ← Polynomial.leadingCoeff,
        hgm_lc, one_pow]

private lemma oddLeadFrequency_lower_bound {n r : ℕ} (hn : 2 ≤ n) :
    1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2)) ≤
      oddLeadFrequency n (r * (n * (n - 1))) (2 ^ (r * (n * (n - 1)) + 1)) := by
  classical
  set k := r * (n * (n - 1))
  set M := 2 ^ (k + 1)
  let q : Fin (n + 1) → ℕ := fun i => k - r * (n - i.val)
  have hqr_le : ∀ i : Fin (n + 1), r * (n - i.val) ≤ k := by
    intro i
    apply Nat.mul_le_mul_left r
    have h1 : n - i.val ≤ n := Nat.sub_le n i.val
    have h2 : n ≤ n * (n - 1) := Nat.le_mul_of_pos_right n (by omega)
    exact h1.trans h2
  let dom : Finset (Fin (n + 1) → ℕ) :=
    Fintype.piFinset fun i : Fin (n + 1) => Finset.range (2 ^ q i)
  let φ : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) :=
    fun u i => 2 ^ (r * (n - i.val)) * (2 * u i + if witnessCoeff n i = 0 then 2 else 1)
  have hcard_le : dom.card ≤ population (n := n) (fun a =>
      Odd (a (Fin.last n)) ∧ exactOrder k (poly a).discr) M := by
    simp only [population]
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro u hu
      have hub : ∀ i, u i < 2 ^ q i := fun i =>
        Finset.mem_range.mp (Fintype.mem_piFinset.mp hu i)
      let b : Fin (n + 1) → ℕ := fun i => 2 * u i + if witnessCoeff n i = 0 then 2 else 1
      have hbmod : ∀ i, b i % 2 = witnessCoeff n i % 2 := by
        intro i
        have hc : witnessCoeff n i = 0 ∨ witnessCoeff n i = 1 := by
          dsimp only [witnessCoeff]
          split_ifs <;> simp
        rcases hc with h0 | h1
        · simp [b, h0]
        · simp [b, h1]
      have hb_pos : ∀ i, 0 < b i := by
        intro i; dsimp only [b]; split_ifs <;> omega
      have hb_le : ∀ i, b i ≤ 2 ^ (q i + 1) := by
        intro i
        have := hub i
        dsimp only [b]
        rw [pow_succ]
        split_ifs <;> omega
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Ioc.mpr ?_, ?_, ?_⟩
      · constructor
        · exact Nat.mul_pos (by positivity) (hb_pos i)
        · change 2 ^ (r * (n - i.val)) * b i ≤ 2 ^ (k + 1)
          calc 2 ^ (r * (n - i.val)) * b i
              ≤ 2 ^ (r * (n - i.val)) * 2 ^ (q i + 1) :=
                Nat.mul_le_mul_left _ (hb_le i)
            _ = 2 ^ (r * (n - i.val) + (q i + 1)) := (pow_add 2 _ _).symm
            _ = 2 ^ (k + 1) := by
                congr 1
                have := hqr_le i
                dsimp only [q]; omega
      · change Odd (2 ^ (r * (n - (Fin.last n).val)) * b (Fin.last n))
        have hlast : b (Fin.last n) = 2 * u (Fin.last n) + 1 := by
          simp [b, witnessCoeff_last]
        rw [Fin.val_last, Nat.sub_self, mul_zero, pow_zero, one_mul, hlast]
        exact ⟨u (Fin.last n), rfl⟩
      · have hsc : (poly (φ u)).discr =
            (2 : ℤ) ^ k * (poly b).discr := by
          have h := discr_scale_eq hn (s := 2 ^ r) (by positivity)
            (Nat.ne_of_gt (hb_pos (Fin.last n))) (a := φ u) (b := b) (fun i => by
              dsimp only [φ, b]
              rw [← pow_mul])
          simpa [Nat.cast_pow, ← pow_mul, mul_assoc, mul_left_comm, k] using h
        have hb_odd : ¬ (2 : ℤ) ∣ (poly b).discr := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hcongr := discr_congr_poly_mod (n := n) (m := 2) (by omega)
            (Nat.ne_of_gt (hb_pos (Fin.last n)))
            (by rw [witnessCoeff_last]; norm_num) hbmod
          rw [hcongr]
          exact witness_discr_odd hn
        rw [exactOrder, hsc]
        refine ⟨dvd_mul_right _ _, ?_⟩
        intro hd
        rw [pow_succ] at hd
        have hd2 : (2 : ℤ) ∣ (poly b).discr :=
          (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ k ≠ 0)).mp hd
        exact hb_odd hd2
    · intro u₁ _ u₂ _ heq
      ext i
      have h := congr_fun heq i
      dsimp only [φ] at h
      have h1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (r * (n - i.val))) h
      omega
  have hdom_card : dom.card = 2 ^ (∑ i : Fin (n + 1), q i) := by
    simp [dom, Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum]
  have hsum_q : (∑ i : Fin (n + 1), q i) + r * (n * (n + 1) / 2) = (n + 1) * k := by
    have h1 : (∑ i : Fin (n + 1), q i) + ∑ i : Fin (n + 1), r * (n - i.val) =
        ∑ _i : Fin (n + 1), k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hqr_le i
      dsimp only [q]; omega
    have h2 : ∑ i : Fin (n + 1), (n - i.val) = n * (n + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => n - x)]
      have h := Finset.sum_range_reflect (fun x => x) (n + 1)
      have hEq : ∑ x ∈ Finset.range (n + 1), (n - x) = ∑ x ∈ Finset.range (n + 1), x := by
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx; omega
      rw [hEq, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, h2] at h1
    exact h1
  rw [oddLeadFrequency]
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ (n + 1) := by positivity
  calc 1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2))
      = (2 : ℝ) ^ (∑ i : Fin (n + 1), q i) / (M : ℝ) ^ (n + 1) := by
        have hMpow : (M : ℝ) ^ (n + 1) =
            (2 : ℝ) ^ ((n + 1) * k + (n + 1)) := by
          simp only [M, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
          congr 1; ring
        rw [hMpow]
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
        congr 1; omega
    _ = (dom.card : ℝ) / (M : ℝ) ^ (n + 1) := by rw [hdom_card]; push_cast; rfl
    _ ≤ (population (n := n) (fun a =>
          Odd (a (Fin.last n)) ∧ exactOrder k (poly a).discr) M : ℝ) / (M : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hM_pos.le

end OMA.P_mo_250671_c2

theorem OMA.solution : type_of% @OMA.S_mo_250671_c2.main := by
  intro n hn
  have h1 : ∀ k : ℕ, Tendsto (frequency n k) atTop (𝓝 (mass n k)) := by
    intro k
    exact OMA.P_mo_250671_c2.tendsto_periodic_density (by positivity : 0 < 2 ^ (k + 1))
      (fun a => exactOrder k (poly a).discr)
      (fun a b ha hb hmod =>
        OMA.P_mo_250671_c2.exactOrder_iff_of_mod (by omega)
          (Nat.ne_of_gt (ha (Fin.last n))) (Nat.ne_of_gt (hb (Fin.last n))) hmod)
  have h2 : ∀ k : ℕ, Tendsto (tailFrequency n k) atTop (𝓝 (tailMass n k)) := by
    intro k
    exact OMA.P_mo_250671_c2.tendsto_periodic_density (by positivity : 0 < 2 ^ k)
      (fun a => (2 : ℤ) ^ k ∣ (poly a).discr)
      (fun a b ha hb hmod => by
        simpa [Nat.cast_pow] using OMA.P_mo_250671_c2.dvd_discr_iff_of_mod (by omega)
          (Nat.ne_of_gt (ha (Fin.last n))) (Nat.ne_of_gt (hb (Fin.last n))) hmod)
  have h3 : ∀ r : ℕ, ∃ p : ℝ,
      Tendsto (oddLeadFrequency n (r * (n * (n - 1)))) atTop (𝓝 p) ∧
      1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2)) ≤ p ∧
      p ≤ mass n (r * (n * (n - 1))) := by
    intro r
    set k := r * (n * (n - 1))
    refine ⟨oddLeadFrequency n k (2 ^ (k + 1)), ?_, ?_, ?_⟩
    · exact OMA.P_mo_250671_c2.tendsto_periodic_density (by positivity : 0 < 2 ^ (k + 1))
        (fun a => Odd (a (Fin.last n)) ∧ exactOrder k (poly a).discr)
        (fun a b ha hb hmod => by
          have hodd : Odd (a (Fin.last n)) ↔ Odd (b (Fin.last n)) := by
            have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
            have hm2 : a (Fin.last n) % 2 = b (Fin.last n) % 2 := by
              calc a (Fin.last n) % 2 = (a (Fin.last n) % 2 ^ (k + 1)) % 2 :=
                    (Nat.mod_mod_of_dvd _ hd).symm
                _ = (b (Fin.last n) % 2 ^ (k + 1)) % 2 := by rw [hmod (Fin.last n)]
                _ = b (Fin.last n) % 2 := Nat.mod_mod_of_dvd _ hd
            simp [Nat.odd_iff, hm2]
          exact and_congr hodd (OMA.P_mo_250671_c2.exactOrder_iff_of_mod (by omega)
            (Nat.ne_of_gt (ha (Fin.last n))) (Nat.ne_of_gt (hb (Fin.last n))) hmod))
    · exact OMA.P_mo_250671_c2.oddLeadFrequency_lower_bound hn
    · simp only [oddLeadFrequency, mass, frequency]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by
        simp only [population]
        refine Finset.card_le_card fun a ha => ?_
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.2⟩)
  have hstep_n : 4 ≤ n → 1 + n * (n + 1) / 2 ≤ n * (n - 1) := by
    intro hn4
    have hmul : 2 * (n * (n + 1) / 2) ≤ n * (n + 1) := Nat.mul_div_le _ _
    have h1 : 2 * (1 + n * (n + 1) / 2) ≤ 2 * (n * (n - 1)) := by
      zify [show 1 ≤ n by omega] at hmul ⊢
      nlinarith
    omega
  have h4 : 4 ≤ n → Tendsto (fun r : ℕ =>
      (2 : ℝ) ^ (r * (n * (n - 1))) * mass n (r * (n * (n - 1)))) atTop atTop := by
    intro hn4
    have hlow : ∀ r : ℕ,
        (2 : ℝ) ^ r / (2 : ℝ) ^ (n + 1) ≤
          (2 : ℝ) ^ (r * (n * (n - 1))) * mass n (r * (n * (n - 1))) := by
      intro r
      obtain ⟨p, _, hp1, hp2⟩ := h3 r
      have hpm : 1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2)) ≤
          mass n (r * (n * (n - 1))) := hp1.trans hp2
      have hexp : r + r * (n * (n + 1) / 2) ≤ r * (n * (n - 1)) := by
        calc r + r * (n * (n + 1) / 2) = r * (1 + n * (n + 1) / 2) := by ring
          _ ≤ r * (n * (n - 1)) := Nat.mul_le_mul_left r (hstep_n hn4)
      calc (2 : ℝ) ^ r / (2 : ℝ) ^ (n + 1)
          = (2 : ℝ) ^ (r + r * (n * (n + 1) / 2)) *
              (1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2))) := by
            rw [mul_one_div, pow_add (2 : ℝ) r, pow_add (2 : ℝ) (n + 1)]
            field_simp
        _ ≤ (2 : ℝ) ^ (r * (n * (n - 1))) * mass n (r * (n * (n - 1))) := by
            apply mul_le_mul _ hpm (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hexp
    have ht : Tendsto (fun r : ℕ => (2 : ℝ) ^ r / (2 : ℝ) ^ (n + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_div_const
        (by positivity)
    exact tendsto_atTop_mono hlow ht
  have h5 : 4 ≤ n → Tendsto (fun k : ℕ => (2 : ℝ) ^ k * tailMass n k) atTop atTop := by
    intro hn4
    set m := n * (n - 1)
    have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
    have hlow : ∀ k : ℕ,
        ((2 : ℝ) ^ (k / m + 1) / (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ m ≤
          (2 : ℝ) ^ k * tailMass n k := by
      intro k
      set r := k / m + 1
      have hkr_le : k ≤ r * m := by
        have := Nat.div_add_mod k m
        have := Nat.mod_lt k hm_pos
        dsimp only [r]; nlinarith
      have hrm_le : r * m ≤ k + m := by
        have := Nat.div_mul_le_self k m
        dsimp only [r]; nlinarith
      have htm_eq : tailMass n k = tailFrequency n k (2 ^ (r * m + 1)) := by
        have hper : ∀ (a b : Fin (n + 1) → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
            (∀ i, a i % 2 ^ k = b i % 2 ^ k) →
            ((2 : ℤ) ^ k ∣ (poly a).discr ↔ (2 : ℤ) ^ k ∣ (poly b).discr) := by
          intro a b ha hb hmod
          simpa [Nat.cast_pow] using OMA.P_mo_250671_c2.dvd_discr_iff_of_mod (by omega)
            (Nat.ne_of_gt (ha (Fin.last n))) (Nat.ne_of_gt (hb (Fin.last n))) hmod
        set t := 2 ^ (r * m + 1 - k)
        have ht_mul : t * 2 ^ k = 2 ^ (r * m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [tailFrequency, ← ht_mul,
            OMA.P_mo_250671_c2.population_mul_eq (by positivity : 0 < 2 ^ k) _ hper]
        simp only [tailMass, tailFrequency, Nat.cast_mul, Nat.cast_pow, mul_pow]
        have h2ne : (t : ℝ) ^ (n + 1) ≠ 0 := by positivity
        exact (mul_div_mul_left _ _ h2ne).symm
      have hm_le_tm : mass n (r * m) ≤ tailMass n k := by
        rw [htm_eq, mass, frequency, tailFrequency]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (by
          simp only [population]
          refine Finset.card_le_card fun a ha => ?_
          simp only [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, (pow_dvd_pow (2 : ℤ) hkr_le).trans ha.2.1⟩)
      obtain ⟨p, _, hp1, hp2⟩ := h3 r
      have hrm_low : (2 : ℝ) ^ r / (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (r * m) * mass n (r * m) := by
        have hpm : 1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2)) ≤ mass n (r * m) := hp1.trans hp2
        have hexp : r + r * (n * (n + 1) / 2) ≤ r * m := by
          calc r + r * (n * (n + 1) / 2) = r * (1 + n * (n + 1) / 2) := by ring
            _ ≤ r * m := Nat.mul_le_mul_left r (hstep_n hn4)
        calc (2 : ℝ) ^ r / (2 : ℝ) ^ (n + 1)
            = (2 : ℝ) ^ (r + r * (n * (n + 1) / 2)) *
                (1 / (2 : ℝ) ^ (n + 1 + r * (n * (n + 1) / 2))) := by
              rw [mul_one_div, pow_add (2 : ℝ) r, pow_add (2 : ℝ) (n + 1)]
              field_simp
          _ ≤ (2 : ℝ) ^ (r * m) * mass n (r * m) :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp) hpm (by positivity) (by positivity)
      calc ((2 : ℝ) ^ r / (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ m
          ≤ ((2 : ℝ) ^ (r * m) * mass n (r * m)) / (2 : ℝ) ^ m :=
            div_le_div_of_nonneg_right hrm_low (by positivity)
        _ ≤ ((2 : ℝ) ^ (k + m) * tailMass n k) / (2 : ℝ) ^ m := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hrm_le) hm_le_tm
              (by simp only [mass, frequency]; positivity) (by positivity)
        _ = (2 : ℝ) ^ k * tailMass n k := by
            rw [pow_add]; field_simp
    have hdiv_top : Tendsto (fun k : ℕ => k / m + 1) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨b * m, fun k hk => ?_⟩
      have : b ≤ k / m := (Nat.le_div_iff_mul_le hm_pos).mpr hk
      omega
    have ht : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k / m + 1) / (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ m)
        atTop atTop :=
      (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        hdiv_top).atTop_div_const (by positivity)).atTop_div_const (by positivity)
    exact tendsto_atTop_mono hlow ht
  exact ⟨h1, h2, h3, h4, h5⟩
