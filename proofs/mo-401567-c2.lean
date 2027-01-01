import OMAStatements.S_mo_401567_c2

open OMA.S_mo_401567_c2
open Polynomial
open scoped BigOperators

private noncomputable def cusp : Subalgebra ℂ ℂ[X] :=
  Algebra.adjoin ℂ ({X ^ 2, X ^ 3} : Set ℂ[X])

private theorem sq_mem : (X : ℂ[X]) ^ 2 ∈ cusp :=
  Algebra.subset_adjoin (by simp)

private theorem cube_mem : (X : ℂ[X]) ^ 3 ∈ cusp :=
  Algebra.subset_adjoin (by simp)

private theorem cusp_pow_mem (n : ℕ) (h : 2 ≤ n) : (X : ℂ[X]) ^ n ∈ cusp := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn
    · exact sq_mem
    · exact cube_mem
    rw [show n = 2 + (n - 2) by omega, pow_add]
    exact cusp.mul_mem sq_mem (ih (n - 2) (by omega) (by omega))

private theorem shift_mem (p : ℂ[X]) : X ^ 2 * p ∈ cusp := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add]
    exact cusp.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm (X ^ 2) (C a),
      mul_assoc, ← pow_add]
    exact cusp.mul_mem (cusp.algebraMap_mem a) (cusp_pow_mem _ (by omega))

private theorem cusp_coeff_one (p : cusp) : (p : ℂ[X]).coeff 1 = 0 := by
  obtain ⟨p, hp⟩ := p
  change p.coeff 1 = 0
  change p ∈ Algebra.adjoin ℂ ({X ^ 2, X ^ 3} : Set ℂ[X]) at hp
  induction hp using Algebra.adjoin_induction with
  | mem q hq =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> simp [coeff_X_pow]
  | algebraMap a => simp
  | add q r hq hr hq' hr' => simp [hq', hr']
  | mul q r hq hr hq' hr' =>
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, hq', hr']

private theorem cusp_finite : Module.Finite cusp ℂ[X] := by
  let p : cusp := ⟨X ^ 2, sq_mem⟩
  have hi : IsIntegral cusp (X : ℂ[X]) := by
    refine ⟨X ^ 2 - C p, monic_X_pow_sub_C p (by decide), ?_⟩
    simp [p]
  have ht : Algebra.adjoin cusp ({X} : Set ℂ[X]) = ⊤ := by
    suffices hall : ∀ q : ℂ[X], q ∈ Algebra.adjoin cusp ({X} : Set ℂ[X]) from
      top_unique (fun q _ => hall q)
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact Subalgebra.mul_mem _ (by
        simpa using (Algebra.adjoin cusp ({X} : Set ℂ[X])).algebraMap_mem (algebraMap ℂ cusp a))
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  constructor
  simpa [ht] using hi.fg_adjoin_singleton

private theorem cusp_degree : HasDegree cusp 1 := by
  refine ⟨fun _ => 1, ?_, fun b => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h : (c i : ℂ[X]) = 0 := by simpa [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) i] using hc
    exact Subtype.ext h
  · refine ⟨⟨X ^ 2, sq_mem⟩, ?_, fun _ => ⟨X ^ 2 * b, shift_mem b⟩, ?_⟩
    · intro h
      have hh := congrArg Subtype.val h
      exact (pow_ne_zero _ X_ne_zero) hh
    · simp [Fin.sum_univ_one]

private theorem cusp_fiber (x : cusp →ₐ[ℂ] ℂ) :
    Nonempty ({w : ℂ[X] →ₐ[ℂ] ℂ // w.comp cusp.val = x} ≃ Fin 1) := by
  let p : cusp := ⟨X ^ 2, sq_mem⟩
  let q : cusp := ⟨X ^ 3, cube_mem⟩
  let u := x p
  let v := x q
  have huv : v ^ 2 = u ^ 3 := by
    have h : q ^ 2 = p ^ 3 := Subtype.ext (by change ((X : ℂ[X]) ^ 3) ^ 2 = (X ^ 2) ^ 3; ring)
    simpa [u, v] using congrArg x h
  let z := if u = 0 then 0 else v / u
  have hz₂ : z ^ 2 = u := by
    by_cases h : u = 0
    · simp [z, h]
    · rw [show z = v / u by simp [z, h], div_pow, div_eq_iff (pow_ne_zero _ h), huv]
      ring
  have hz₃ : z ^ 3 = v := by
    by_cases h : u = 0
    · have hv : v = 0 := by simpa [h] using huv
      simp [z, h, hv]
    · calc
        z ^ 3 = z ^ 2 * z := by ring
        _ = v := by rw [hz₂]; simp [z, h, mul_div_cancel₀]
  let w : ℂ[X] →ₐ[ℂ] ℂ := aeval z
  have hw : w.comp cusp.val = x := by
    apply AlgHom.ext
    intro a
    obtain ⟨a, ha⟩ := a
    change a ∈ Algebra.adjoin ℂ ({X ^ 2, X ^ 3} : Set ℂ[X]) at ha
    change w a = x ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem b hb =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · simpa [w, u, p] using hz₂
      · simpa [w, v, q] using hz₃
    | algebraMap a => exact (w.commutes a).trans (x.commutes a).symm
    | add b c hb hc hb' hc' =>
      change w (b + c) = x (⟨b, hb⟩ + ⟨c, hc⟩)
      simp [hb', hc']
    | mul b c hb hc hb' hc' =>
      change w (b * c) = x (⟨b, hb⟩ * ⟨c, hc⟩)
      simp [hb', hc']
  have hun (f : {w : ℂ[X] →ₐ[ℂ] ℂ // w.comp cusp.val = x}) : f = ⟨w, hw⟩ := by
    apply Subtype.ext
    apply Polynomial.algHom_ext
    have h₂ := DFunLike.congr_fun f.property p
    have h₃ := DFunLike.congr_fun f.property q
    change f.val (X ^ 2) = u at h₂
    change f.val (X ^ 3) = v at h₃
    rw [map_pow] at h₂ h₃
    change f.val X = aeval z X
    rw [aeval_X]
    by_cases h : u = 0
    · have hf : f.val X = 0 := by simpa [h] using h₂
      simp [z, h, hf]
    · rw [show z = v / u by simp [z, h], eq_div_iff h, ← h₂, ← h₃]
      ring
  exact ⟨⟨fun _ => 0, fun _ => ⟨w, hw⟩, fun f => (hun f).symm, fun _ => Subsingleton.elim _ _⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401567_c2.main) := by
  intro h
  let x := (aeval (0 : ℂ)).comp cusp.val
  have hfg : cusp.FG := ⟨{X ^ 2, X ^ 3}, by simp [cusp]⟩
  obtain ⟨s, hs, y, hy, hspan⟩ :=
    h ℂ[X] cusp hfg cusp_finite 1 (by decide) cusp_degree cusp_fiber x
  obtain ⟨n, c, hc⟩ := hspan X
  have hzero : (s : ℂ[X]).coeff 0 ≠ 0 := by
    simpa [x, aeval_def, coeff_zero_eq_eval_zero] using hs
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) hc
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, cusp_coeff_one,
    mul_comm _ (X : ℂ[X]), coeff_X_mul,
    coeff_zero_eq_eval_zero] at h1
  exact (pow_ne_zero n hzero) (by simpa only [coeff_zero_eq_eval_zero, eval_pow] using h1)
