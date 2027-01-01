import OMAReductions.R_mo_370516_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_370516_R1_H2_R1_H1

open OMA.S_mo_370516 OMA.R_mo_370516_R1 OMA.R_mo_370516_R1_H2_R1

private noncomputable def AlgReal : IntermediateField ℚ ℝ :=
  Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ hx => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr hx)

private def AlgScissorsCongruent (P Q : List QTet) : Prop :=
  ∃ pieces : List (RTet × Matrix (Fin 3) (Fin 3) ℝ × R3),
    (∀ p ∈ pieces,
      (∀ i j, p.1 i j ∈ AlgReal) ∧
      (∀ i j, p.2.1 i j ∈ AlgReal) ∧
      (∀ i, p.2.2 i ∈ AlgReal)) ∧
    (∀ p ∈ pieces, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
    pieces.Pairwise (fun p₁ p₂ =>
      Disjoint (interior (tetSet p₁.1)) (interior (tetSet p₂.1))) ∧
    pieces.Pairwise (fun p₁ p₂ =>
      Disjoint
        (interior (applyIso p₁.2.1 p₁.2.2 '' tetSet p₁.1))
        (interior (applyIso p₂.2.1 p₂.2.2 '' tetSet p₂.1))) ∧
    (⋃ p ∈ pieces, tetSet p.1) = polyUnion P ∧
    (⋃ p ∈ pieces, applyIso p.2.1 p.2.2 '' tetSet p.1) = polyUnion Q

/-! ### Proof of H1 -/

private def encQ (r : ℚ) : QEnc :=
  (r.num, r.den - 1)

private lemma evalQ_encQ (r : ℚ) : evalQ (encQ r) = (r : ℝ) := by
  unfold evalQ encQ
  have hden : 1 ≤ r.den := r.den_pos
  have hcast : ((r.den - 1 : ℕ) : ℝ) + 1 = (r.den : ℝ) := by
    rw [Nat.cast_sub hden]
    ring
  rw [hcast, Rat.cast_def]

private lemma list_zipIdx_map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).zipIdx = (List.range n).map fun k => (f k, k) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append, ih]
    simp

private lemma list_sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma evalPoly_of_poly (q : Polynomial ℤ) (y : ℝ) :
    evalPoly ((List.range (q.natDegree + 1)).map fun k => q.coeff k) y =
      Polynomial.aeval y q := by
  unfold evalPoly
  rw [list_zipIdx_map_range, List.map_map]
  have hsum : ((List.range (q.natDegree + 1)).map
      ((fun p : ℤ × ℕ => (p.1 : ℝ) * y ^ p.2) ∘ fun k => (q.coeff k, k))).sum =
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k : ℝ) * y ^ k :=
    list_sum_map_range (fun k => (q.coeff k : ℝ) * y ^ k) (q.natDegree + 1)
  rw [hsum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  rfl

private lemma exists_int_poly_of_rat_poly (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ ∀ y : ℝ, Polynomial.aeval y q = 0 ↔ Polynomial.aeval y p = 0 := by
  let D : ℕ := p.support.prod fun k => (p.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (p.coeff k).den_pos
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  let q : Polynomial ℤ :=
    ∑ k ∈ p.support, Polynomial.C (((D / (p.coeff k).den : ℕ) : ℤ) * (p.coeff k).num) *
      Polynomial.X ^ k
  have hcoeff_cast : ∀ k ∈ p.support,
      ((((D / (p.coeff k).den : ℕ) : ℤ) * (p.coeff k).num : ℤ) : ℝ) =
        (D : ℝ) * (p.coeff k : ℝ) := by
    intro k hk
    have hdvd : (p.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
    have hmul : (D / (p.coeff k).den) * (p.coeff k).den = D := Nat.div_mul_cancel hdvd
    have hden_ne : ((p.coeff k).den : ℝ) ≠ 0 := by positivity
    rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    have hmulR : ((D / (p.coeff k).den : ℕ) : ℝ) * ((p.coeff k).den : ℝ) = (D : ℝ) := by
      exact_mod_cast hmul
    field_simp [hden_ne]
    calc ((D / (p.coeff k).den : ℕ) : ℝ) * ((p.coeff k).num : ℝ) * ((p.coeff k).den : ℝ)
        = ((D / (p.coeff k).den : ℕ) : ℝ) * ((p.coeff k).den : ℝ) * ((p.coeff k).num : ℝ) := by ring
      _ = (D : ℝ) * ((p.coeff k).num : ℝ) := by rw [hmulR]
      _ = ((p.coeff k).num : ℝ) * (D : ℝ) := by ring
  have haeval : ∀ y : ℝ, Polynomial.aeval y q = (D : ℝ) * Polynomial.aeval y p := by
    intro y
    rw [map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_intCast, eq_ratCast,
      hcoeff_cast k hk]
    ring
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hne : ∃ k ∈ p.support, p.coeff k ≠ 0 := by
      obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hp
      exact ⟨k, hk, Polynomial.mem_support_iff.mp hk⟩
    obtain ⟨k, hk, hpk⟩ := hne
    have hqk : q.coeff k = 0 := by rw [hq0]; simp
    have hqk_val : q.coeff k = ((D / (p.coeff k).den : ℕ) : ℤ) * (p.coeff k).num := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq p.support k]
      simp [hk]
    rw [hqk_val] at hqk
    have h1 : (D / (p.coeff k).den : ℕ) ≠ 0 := by
      have hdvd : (p.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hmul : (D / (p.coeff k).den) * (p.coeff k).den = D := Nat.div_mul_cancel hdvd
      intro h0
      rw [h0, zero_mul] at hmul
      omega
    have h2 : (p.coeff k).num ≠ 0 := Rat.num_ne_zero.mpr hpk
    have h1' : ((D / (p.coeff k).den : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr h1
    exact mul_ne_zero h1' h2 hqk
  refine ⟨q, hq_ne, fun y => ?_⟩
  rw [haeval y, mul_eq_zero]
  simp [hD_ne]

private lemma exists_representsAlg {x : ℝ} (hx : x ∈ AlgReal) :
    ∃ a : AlgEnc, RepresentsAlg a x := by
  have hx' : IsIntegral ℚ x := hx
  have halg : IsAlgebraic ℚ x := (isAlgebraic_iff_isIntegral (K := ℚ)).mpr hx'
  obtain ⟨p, hp_ne, hp_root⟩ := halg
  obtain ⟨q, hq_ne, hq_iff⟩ := exists_int_poly_of_rat_poly p hp_ne
  let cs : List ℤ := (List.range (q.natDegree + 1)).map fun k => q.coeff k
  have hcs_nz : cs.any (· ≠ 0) = true := by
    rw [List.any_eq_true]
    refine ⟨q.coeff q.natDegree, ?_, by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hq_ne]⟩
    exact List.mem_map.mpr ⟨q.natDegree, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
  let qR : Polynomial ℝ := q.map (Int.castRingHom ℝ)
  have hqR_ne : qR ≠ 0 := by
    intro h0
    apply hq_ne
    ext k
    have hk : qR.coeff k = 0 := by rw [h0]; simp
    simp only [qR, Polynomial.coeff_map, eq_intCast] at hk
    exact Int.cast_eq_zero.mp hk
  have heval_eq : ∀ y : ℝ, evalPoly cs y = qR.eval y := by
    intro y
    rw [evalPoly_of_poly, Polynomial.aeval_def, Polynomial.eval_map]
    rfl
  let S : Finset ℝ := qR.roots.toFinset.erase x
  let δ : ℝ := if hS : S.Nonempty then (S.image fun y => |y - x|).min' (hS.image _) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hS
    · rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      exact abs_pos.mpr (sub_ne_zero.mpr hyx)
    · norm_num
  have hδ_le : ∀ y ∈ S, δ ≤ |y - x| := by
    intro y hy
    have hS : S.Nonempty := ⟨y, hy⟩
    dsimp only [δ]
    rw [dif_pos hS]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)
  obtain ⟨rlo, hrlo1, hrlo2⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
  obtain ⟨rhi, hrhi1, hrhi2⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
  refine ⟨(cs, encQ rlo, encQ rhi), ?_, ?_, ?_, ?_, ?_⟩
  · exact hcs_nz
  · rw [evalQ_encQ, evalQ_encQ]; linarith
  · rw [evalQ_encQ, evalQ_encQ]; exact ⟨hrlo2.le, hrhi1.le⟩
  · rw [evalPoly_of_poly]; exact (hq_iff x).mpr hp_root
  · intro y hy hpy
    rw [evalQ_encQ, evalQ_encQ] at hy
    by_contra hyx
    have hyroot : y ∈ qR.roots :=
      (Polynomial.mem_roots hqR_ne).mpr (by rw [Polynomial.IsRoot, ← heval_eq]; exact hpy)
    have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyx, Multiset.mem_toFinset.mpr hyroot⟩
    have hle : δ ≤ |y - x| := hδ_le y hyS
    have hlt : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith

theorem proof_H1 :
    ∀ P Q : List QTet, AlgScissorsCongruent P Q →
      ∃ cert : List (AlgTet × AlgIso), ValidScissorsCert P Q cert := by
  intro P Q ⟨pieces, halg, hdet, hpw1, hpw2, hu1, hu2⟩
  have henc : ∀ p ∈ pieces, ∃ enc : AlgTet × AlgIso,
      (∀ i j, RepresentsAlg (enc.1 i j) (p.1 i j)) ∧
      (∀ i j, RepresentsAlg (enc.2.1 i j) (p.2.1 i j)) ∧
      (∀ i, RepresentsAlg (enc.2.2 i) (p.2.2 i)) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := halg p hp
    refine ⟨(fun i j => Classical.choose (exists_representsAlg (h1 i j)),
      (fun i j => Classical.choose (exists_representsAlg (h2 i j)),
       fun i => Classical.choose (exists_representsAlg (h3 i)))), ?_, ?_, ?_⟩
    · intro i j; exact Classical.choose_spec (exists_representsAlg (h1 i j))
    · intro i j; exact Classical.choose_spec (exists_representsAlg (h2 i j))
    · intro i; exact Classical.choose_spec (exists_representsAlg (h3 i))
  choose encF hencF using henc
  refine ⟨pieces.attach.map fun p => encF p.1 p.2, pieces, ?_, hdet, hpw1, hpw2, hu1, hu2⟩
  rw [List.forall₂_map_left_iff]
  have hself : ∀ L : List (RTet × Matrix (Fin 3) (Fin 3) ℝ × R3),
      List.Forall₂ (fun (a : {x // x ∈ L}) b => a.1 = b) L.attach L := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.attach_cons, List.forall₂_cons, true_and]
      rw [List.forall₂_map_left_iff]
      exact ih
  refine (hself pieces).imp ?_
  rintro ⟨p, hp⟩ q rfl
  exact hencF p hp

end OMA.P_mo_370516_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1.H1 :=
  OMA.P_mo_370516_R1_H2_R1_H1.proof_H1
