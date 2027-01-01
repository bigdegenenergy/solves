import OMAReductions.R_mo_370516_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_370516_R1_H2_R1_H2

open OMA.S_mo_370516 OMA.R_mo_370516_R1 OMA.R_mo_370516_R1_H2_R1
open scoped BigOperators TensorProduct

private noncomputable def AlgReal : IntermediateField ℚ ℝ :=
  Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ hx => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr hx)

private def orthTet (x y z : ℝ) : RTet := fun i =>
  match i with
  | 0 => ![0, 0, 0]
  | 1 => ![x, 0, 0]
  | 2 => ![x, y, 0]
  | 3 => ![x, y, z]

private lemma orthParam_pos {y z : AlgReal} (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ)) :
    0 < ((z ^ 2 / (y ^ 2 + z ^ 2) : AlgReal) : ℝ) := by
  simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_pow]
  positivity

private lemma orthParam_lt_one {y z : AlgReal} (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ)) :
    ((z ^ 2 / (y ^ 2 + z ^ 2) : AlgReal) : ℝ) < 1 := by
  simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_pow]
  rw [div_lt_one (by positivity)]
  nlinarith

private lemma frac_pos {a b : AlgReal} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    0 < ((a / (a + b) : AlgReal) : ℝ) := by
  simp only [IntermediateField.coe_div, IntermediateField.coe_add]
  positivity

private lemma frac_lt_one {a b : AlgReal} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    ((a / (a + b) : AlgReal) : ℝ) < 1 := by
  simp only [IntermediateField.coe_div, IntermediateField.coe_add]
  rw [div_lt_one (by linarith)]
  linarith

private lemma mul_pos_alg {u v : AlgReal} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    0 < ((u * v : AlgReal) : ℝ) := by
  simp only [IntermediateField.coe_mul]
  positivity

private lemma mul_lt_one_alg {u v : AlgReal} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (hv0 : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1) :
    ((u * v : AlgReal) : ℝ) < 1 := by
  simp only [IntermediateField.coe_mul]
  nlinarith

private lemma add_pos_alg {a b : AlgReal} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    0 < ((a + b : AlgReal) : ℝ) := by
  simp only [IntermediateField.coe_add]
  linarith

private def IsSydlerMap (X : Type) [AddCommGroup X] [Module AlgReal X]
    (T : ∀ u v : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < (v : ℝ) → (v : ℝ) < 1 → X) : Prop :=
  (∀ u v hu0 hu1 hv0 hv1,
    T u v hu0 hu1 hv0 hv1 = T v u hv0 hv1 hu0 hu1) ∧
  (∀ u v w hu0 hu1 hv0 hv1 hw0 hw1,
    T u v hu0 hu1 hv0 hv1 +
      T (u * v) w (mul_pos_alg hu0 hv0) (mul_lt_one_alg hu0 hu1 hv0 hv1) hw0 hw1 =
    T u (v * w) hu0 hu1 (mul_pos_alg hv0 hw0) (mul_lt_one_alg hv0 hv1 hw0 hw1) +
      T v w hv0 hv1 hw0 hw1) ∧
  (∀ a b c : AlgReal, ∀ ha : 0 < (a : ℝ), ∀ hb : 0 < (b : ℝ), ∀ hc : 0 < (c : ℝ),
    a • T (a / (a + b)) ((a + b) / ((a + b) + c))
          (frac_pos ha hb) (frac_lt_one ha hb)
          (frac_pos (add_pos_alg ha hb) hc) (frac_lt_one (add_pos_alg ha hb) hc) +
    b • T (b / (b + a)) ((a + b) / ((a + b) + c))
          (frac_pos hb ha) (frac_lt_one hb ha)
          (frac_pos (add_pos_alg ha hb) hc) (frac_lt_one (add_pos_alg ha hb) hc) =
    b • T (b / (b + c)) ((b + c) / ((b + c) + a))
          (frac_pos hb hc) (frac_lt_one hb hc)
          (frac_pos (add_pos_alg hb hc) ha) (frac_lt_one (add_pos_alg hb hc) ha) +
    c • T (c / (c + b)) ((b + c) / ((b + c) + a))
          (frac_pos hc hb) (frac_lt_one hc hb)
          (frac_pos (add_pos_alg hb hc) ha) (frac_lt_one (add_pos_alg hb hc) ha)) ∧
  (∀ a b c : AlgReal, ∀ ha : 0 < (a : ℝ), ∀ hb : 0 < (b : ℝ), ∀ hc : 0 < (c : ℝ),
    (b * c) • T (b / (b + a)) (c / (c + a))
          (frac_pos hb ha) (frac_lt_one hb ha) (frac_pos hc ha) (frac_lt_one hc ha) +
    (c * a) • T (c / (c + b)) (a / (a + b))
          (frac_pos hc hb) (frac_lt_one hc hb) (frac_pos ha hb) (frac_lt_one ha hb) +
    (a * b) • T (a / (a + c)) (b / (b + c))
          (frac_pos ha hc) (frac_lt_one ha hc) (frac_pos hb hc) (frac_lt_one hb hc) = 0)

/-! ### Section 1: AlgReal closure under sqrt and algebraic properties -/

private lemma algReal_isIntegral (a : AlgReal) : IsIntegral ℚ a := by
  have h1 : IsIntegral ℚ (a : ℝ) := a.2
  exact (IntermediateField.isIntegral_iff).mpr h1

private lemma sqrt_mem_algReal {x : AlgReal} (hx : 0 ≤ (x : ℝ)) : Real.sqrt (x : ℝ) ∈ AlgReal := by
  have h1 : IsIntegral AlgReal (Real.sqrt (x : ℝ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C x (by norm_num)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change (Real.sqrt (x : ℝ)) ^ 2 - (x : ℝ) = 0
      rw [Real.sq_sqrt hx, sub_self]
  haveI : Algebra.IsIntegral ℚ AlgReal := ⟨algReal_isIntegral⟩
  exact isIntegral_trans (Real.sqrt (x : ℝ)) h1

private noncomputable def algSqrt (x : AlgReal) (hx : 0 ≤ (x : ℝ)) : AlgReal :=
  ⟨Real.sqrt (x : ℝ), sqrt_mem_algReal hx⟩

private lemma algSqrt_coe (x : AlgReal) (hx : 0 ≤ (x : ℝ)) :
    ((algSqrt x hx : AlgReal) : ℝ) = Real.sqrt (x : ℝ) := rfl

private lemma algSqrt_sq (x : AlgReal) (hx : 0 ≤ (x : ℝ)) :
    (algSqrt x hx) ^ 2 = x := by
  apply Subtype.ext
  simp [algSqrt, Real.sq_sqrt hx]

private lemma algReal_ext {a b : AlgReal} (h : (a : ℝ) = (b : ℝ)) : a = b :=
  Subtype.ext h

private lemma coe_add_alg (a b : AlgReal) : ((a + b : AlgReal) : ℝ) = (a : ℝ) + (b : ℝ) := rfl
private lemma coe_sub_alg (a b : AlgReal) : ((a - b : AlgReal) : ℝ) = (a : ℝ) - (b : ℝ) := rfl
private lemma coe_mul_alg (a b : AlgReal) : ((a * b : AlgReal) : ℝ) = (a : ℝ) * (b : ℝ) := rfl
private lemma coe_div_alg (a b : AlgReal) : ((a / b : AlgReal) : ℝ) = (a : ℝ) / (b : ℝ) := rfl
private lemma coe_neg_alg (a : AlgReal) : ((-a : AlgReal) : ℝ) = -(a : ℝ) := rfl
private lemma coe_inv_alg (a : AlgReal) : ((a⁻¹ : AlgReal) : ℝ) = (a : ℝ)⁻¹ := rfl
private lemma coe_one_alg : ((1 : AlgReal) : ℝ) = 1 := rfl
private lemma coe_two_alg : ((2 : AlgReal) : ℝ) = 2 := rfl
private lemma coe_zero_alg : ((0 : AlgReal) : ℝ) = 0 := rfl
private lemma coe_pow_alg (a : AlgReal) (n : ℕ) : ((a ^ n : AlgReal) : ℝ) = (a : ℝ) ^ n :=
  SubmonoidClass.coe_pow a n

/-! ### Section 2: Z-module injectivity of AlgReal-modules -/

private noncomputable def divisibleByIntOfModule (X : Type) [AddCommGroup X] [Module AlgReal X] :
    DivisibleBy X ℤ where
  div x n := if n = 0 then 0 else ((n : AlgReal)⁻¹) • x
  div_zero x := by simp
  div_cancel {n} x hn := by
    rw [if_neg hn]
    have hn' : (n : AlgReal) ≠ 0 := Int.cast_ne_zero.mpr hn
    calc n • ((n : AlgReal)⁻¹ • x)
        = (n : AlgReal) • ((n : AlgReal)⁻¹ • x) := (Int.cast_smul_eq_zsmul AlgReal n _).symm
      _ = ((n : AlgReal) * (n : AlgReal)⁻¹) • x := by rw [smul_smul]
      _ = (1 : AlgReal) • x := by rw [mul_inv_cancel₀ hn']
      _ = x := one_smul AlgReal x

private lemma addMonoidHom_extend {X : Type} [AddCommGroup X] [Module AlgReal X]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (g : M →+ X) :
    ∃ h : N →+ X, ∀ m, h (f m) = g m := by
  letI : DivisibleBy X ℤ := divisibleByIntOfModule X
  have hbaer : Module.Baer ℤ X := Module.Baer.of_divisible X
  obtain ⟨h, hh⟩ := hbaer.extension_property f.toIntLinearMap hf g.toIntLinearMap
  refine ⟨h.toAddMonoidHom, fun m => ?_⟩
  have hm := LinearMap.congr_fun hh m
  exact hm

/-! ### Section 3: JKT Theorem 1 for commutative cancellative semigroups -/

private structure CocycleExt (X M : Type*) where
  fst : X
  snd : M

private lemma jkt_thm1 {X : Type} [AddCommGroup X] [Module AlgReal X]
    {M : Type*} (op : M → M → M)
    (hop_comm : ∀ a b, op a b = op b a)
    (hop_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hop_cancel : ∀ a b c, op a c = op b c → a = b)
    (m0 : M)
    (F : M → M → X)
    (hF_sym : ∀ a b, F a b = F b a)
    (hF_coc : ∀ a b c, F a b + F (op a b) c = F a (op b c) + F b c) :
    ∃ f : M → X, ∀ a b, F a b = f a + f b - f (op a b) := by
  let sadd : CocycleExt X M → CocycleExt X M → CocycleExt X M :=
    fun p q => ⟨p.fst + q.fst + F p.snd q.snd, op p.snd q.snd⟩
  have sadd_comm : ∀ p q, sadd p q = sadd q p := by
    intro p q
    simp only [sadd, hF_sym p.snd q.snd, hop_comm p.snd q.snd, add_comm p.fst q.fst]
  have sadd_assoc : ∀ p q r, sadd (sadd p q) r = sadd p (sadd q r) := by
    intro p q r
    simp only [sadd, hop_assoc]
    congr 1
    have hc := hF_coc p.snd q.snd r.snd
    calc p.fst + q.fst + F p.snd q.snd + r.fst + F (op p.snd q.snd) r.snd
        = p.fst + q.fst + r.fst + (F p.snd q.snd + F (op p.snd q.snd) r.snd) := by abel
      _ = p.fst + q.fst + r.fst + (F p.snd (op q.snd r.snd) + F q.snd r.snd) := by rw [hc]
      _ = p.fst + (q.fst + r.fst + F q.snd r.snd) + F p.snd (op q.snd r.snd) := by abel
  have sadd_cancel : ∀ p q r, sadd p r = sadd q r → p = q := by
    intro ⟨x1, a1⟩ ⟨x2, a2⟩ ⟨x3, a3⟩ h
    simp only [sadd, CocycleExt.mk.injEq] at h
    have ha : a1 = a2 := hop_cancel a1 a2 a3 h.2
    subst ha
    have hx : x1 = x2 := by
      have h1 := h.1
      have h2 : x1 + (x3 + F a1 a3) = x2 + (x3 + F a1 a3) := by
        calc x1 + (x3 + F a1 a3) = x1 + x3 + F a1 a3 := by abel
          _ = x2 + x3 + F a1 a3 := h1
          _ = x2 + (x3 + F a1 a3) := by abel
      exact add_right_cancel h2
    subst hx; rfl
  let rel : CocycleExt X M × CocycleExt X M → CocycleExt X M × CocycleExt X M → Prop :=
    fun p q => sadd p.1 q.2 = sadd q.1 p.2
  let setoid : Setoid (CocycleExt X M × CocycleExt X M) := {
    r := rel
    iseqv := {
      refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {p q r} hpq hqr => by
        dsimp only [rel] at hpq hqr ⊢
        apply sadd_cancel _ _ q.2
        calc sadd (sadd p.1 r.2) q.2
            = sadd (sadd p.1 q.2) r.2 := by rw [sadd_assoc, sadd_comm r.2 q.2, ← sadd_assoc]
          _ = sadd (sadd q.1 p.2) r.2 := by rw [hpq]
          _ = sadd (sadd q.1 r.2) p.2 := by rw [sadd_assoc, sadd_comm p.2 r.2, ← sadd_assoc]
          _ = sadd (sadd r.1 q.2) p.2 := by rw [hqr]
          _ = sadd (sadd r.1 p.2) q.2 := by rw [sadd_assoc, sadd_comm q.2 p.2, ← sadd_assoc]
    }
  }
  let E := Quotient setoid
  let e0 : CocycleExt X M := ⟨0, m0⟩
  let qzero : E := Quotient.mk setoid (e0, e0)
  let qadd : E → E → E := Quotient.lift₂
    (fun p q => Quotient.mk setoid (sadd p.1 q.1, sadd p.2 q.2))
    (fun p1 q1 p2 q2 hp hq => by
      apply Quotient.sound
      change sadd (sadd p1.1 q1.1) (sadd p2.2 q2.2) = sadd (sadd p2.1 q2.1) (sadd p1.2 q1.2)
      change sadd p1.1 p2.2 = sadd p2.1 p1.2 at hp
      change sadd q1.1 q2.2 = sadd q2.1 q1.2 at hq
      calc sadd (sadd p1.1 q1.1) (sadd p2.2 q2.2)
          = sadd (sadd p1.1 p2.2) (sadd q1.1 q2.2) := by
            rw [sadd_assoc, ← sadd_assoc q1.1, sadd_comm q1.1 p2.2, sadd_assoc p2.2, ← sadd_assoc]
        _ = sadd (sadd p2.1 p1.2) (sadd q2.1 q1.2) := by rw [hp, hq]
        _ = sadd (sadd p2.1 q2.1) (sadd p1.2 q1.2) := by
            rw [sadd_assoc, ← sadd_assoc p1.2, sadd_comm p1.2 q2.1, sadd_assoc q2.1, ← sadd_assoc])
  let qneg : E → E := Quotient.lift
    (fun p => Quotient.mk setoid (p.2, p.1))
    (fun p1 p2 hp => by
      apply Quotient.sound
      change sadd p1.2 p2.1 = sadd p2.2 p1.1
      change sadd p1.1 p2.2 = sadd p2.1 p1.2 at hp
      rw [sadd_comm p1.2 p2.1, sadd_comm p2.2 p1.1, hp])
  letI : Zero E := ⟨qzero⟩
  letI : Add E := ⟨qadd⟩
  letI : Neg E := ⟨qneg⟩
  letI : AddCommGroup E := {
    add := qadd
    zero := qzero
    neg := qneg
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
      apply Quotient.sound
      change sadd (sadd (sadd p.1 q.1) r.1) (sadd p.2 (sadd q.2 r.2)) =
        sadd (sadd p.1 (sadd q.1 r.1)) (sadd (sadd p.2 q.2) r.2)
      rw [sadd_assoc p.1, sadd_assoc p.2]
    zero_add := fun a => Quotient.inductionOn a fun p => by
      apply Quotient.sound
      change sadd (sadd e0 p.1) p.2 = sadd p.1 (sadd e0 p.2)
      rw [sadd_comm e0 p.1, sadd_assoc, sadd_comm e0 p.2]
    add_zero := fun a => Quotient.inductionOn a fun p => by
      apply Quotient.sound
      change sadd (sadd p.1 e0) p.2 = sadd p.1 (sadd p.2 e0)
      rw [sadd_assoc, sadd_comm e0 p.2]
    add_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
      apply Quotient.sound
      change sadd (sadd p.1 q.1) (sadd q.2 p.2) = sadd (sadd q.1 p.1) (sadd p.2 q.2)
      rw [sadd_comm p.1 q.1, sadd_comm q.2 p.2]
    neg_add_cancel := fun a => Quotient.inductionOn a fun p => by
      apply Quotient.sound
      change sadd (sadd p.2 p.1) e0 = sadd e0 (sadd p.1 p.2)
      rw [sadd_comm p.2 p.1, sadd_comm _ e0]
  }
  let ι : X →+ E := {
    toFun := fun x => Quotient.mk setoid (⟨x, m0⟩, e0)
    map_zero' := rfl
    map_add' := fun x y => by
      apply Quotient.sound
      change sadd ⟨x + y, m0⟩ (sadd e0 e0) = sadd (sadd ⟨x, m0⟩ ⟨y, m0⟩) e0
      simp only [sadd, e0, zero_add, add_zero]
      congr 1
      · have hc := hF_coc m0 m0 m0
        calc x + y + F m0 m0 + F m0 (op m0 m0)
            = x + y + (F m0 (op m0 m0) + F m0 m0) := by abel
          _ = x + y + (F m0 m0 + F (op m0 m0) m0) := by rw [← hc]
          _ = x + y + F m0 m0 + F (op m0 m0) m0 := by abel
      · rw [hop_assoc]
  }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have hrel : sadd ⟨x, m0⟩ e0 = sadd ⟨y, m0⟩ e0 := Quotient.exact hxy
    have heq := sadd_cancel ⟨x, m0⟩ ⟨y, m0⟩ e0 hrel
    exact congrArg CocycleExt.fst heq
  obtain ⟨r, hr⟩ := addMonoidHom_extend ι hι_inj (AddMonoidHom.id X)
  let j : CocycleExt X M → E := fun s => Quotient.mk setoid (sadd s e0, e0)
  have hj_add : ∀ s1 s2, j (sadd s1 s2) = j s1 + j s2 := by
    intro s1 s2
    apply Quotient.sound
    change sadd (sadd (sadd s1 s2) e0) (sadd e0 e0) = sadd (sadd (sadd s1 e0) (sadd s2 e0)) e0
    calc sadd (sadd (sadd s1 s2) e0) (sadd e0 e0)
        = sadd (sadd s1 s2) (sadd e0 (sadd e0 e0)) := sadd_assoc _ _ _
      _ = sadd (sadd s1 s2) (sadd (sadd e0 e0) e0) := by rw [← sadd_assoc e0 e0 e0]
      _ = sadd (sadd (sadd s1 s2) (sadd e0 e0)) e0 := (sadd_assoc _ _ _).symm
      _ = sadd (sadd (sadd s1 e0) (sadd s2 e0)) e0 := by
          congr 1
          calc sadd (sadd s1 s2) (sadd e0 e0)
              = sadd s1 (sadd s2 (sadd e0 e0)) := sadd_assoc _ _ _
            _ = sadd s1 (sadd (sadd s2 e0) e0) := by rw [← sadd_assoc s2 e0 e0]
            _ = sadd s1 (sadd e0 (sadd s2 e0)) := by rw [sadd_comm (sadd s2 e0) e0]
            _ = sadd (sadd s1 e0) (sadd s2 e0) := (sadd_assoc _ _ _).symm
  have hj_split : ∀ x a, j ⟨x, a⟩ = ι x + j ⟨0, a⟩ := by
    intro x a
    apply Quotient.sound
    change sadd (sadd ⟨x, a⟩ e0) (sadd e0 e0) = sadd (sadd ⟨x, m0⟩ (sadd ⟨0, a⟩ e0)) e0
    have hmid : sadd ⟨x, a⟩ e0 = sadd ⟨x, m0⟩ ⟨0, a⟩ := by
      simp only [sadd, e0, add_zero, zero_add, hF_sym a m0, hop_comm a m0]
    rw [hmid]
    calc sadd (sadd ⟨x, m0⟩ ⟨0, a⟩) (sadd e0 e0)
        = sadd ⟨x, m0⟩ (sadd ⟨0, a⟩ (sadd e0 e0)) := sadd_assoc _ _ _
      _ = sadd ⟨x, m0⟩ (sadd (sadd ⟨0, a⟩ e0) e0) := by rw [sadd_assoc]
      _ = sadd (sadd ⟨x, m0⟩ (sadd ⟨0, a⟩ e0)) e0 := (sadd_assoc _ _ _).symm
  refine ⟨fun a => r (j ⟨0, a⟩), fun a b => ?_⟩
  have h1 : j ⟨F a b, op a b⟩ = j ⟨0, a⟩ + j ⟨0, b⟩ := by
    have h0 : sadd ⟨0, a⟩ ⟨0, b⟩ = ⟨F a b, op a b⟩ := by simp [sadd]
    rw [← h0, hj_add]
  have h2 : r (j ⟨0, a⟩) + r (j ⟨0, b⟩) = F a b + r (j ⟨0, op a b⟩) := by
    rw [← map_add, ← h1, hj_split, map_add, hr]
    rfl
  calc F a b = (F a b + r (j ⟨0, op a b⟩)) - r (j ⟨0, op a b⟩) := by abel
    _ = (r (j ⟨0, a⟩) + r (j ⟨0, b⟩)) - r (j ⟨0, op a b⟩) := by rw [← h2]
    _ = _ := by abel

/-! ### Section 4: JKT Theorem 2 via Square-Zero Ring Extension + Hensel/Newton -/

private structure SqZero (X : Type) where
  fst : X
  snd : AlgReal

private lemma SqZero.ext {X : Type} {p q : SqZero X} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  cases p; cases q; congr

private lemma odd_add_on_pos {X : Type} [AddCommGroup X] (g : AlgReal → X)
    (hodd : ∀ a, g (-a) = -g a)
    (hzero : g 0 = 0)
    (hpos : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) → g (a + b) = g a + g b) :
    ∀ a b : AlgReal, g (a + b) = g a + g b := by
  have hpos_sub : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) → g (a - b) = g a - g b := by
    intro a b ha hb
    rcases lt_trichotomy (a : ℝ) (b : ℝ) with hlt | heq | hgt
    · have hba : 0 < ((b - a : AlgReal) : ℝ) := by rw [coe_sub_alg]; linarith
      have h1 := hpos (b - a) a hba ha
      have h2 : (b - a) + a = b := by ring
      rw [h2] at h1
      have h3 : g (a - b) = -g (b - a) := by
        have : a - b = -(b - a) := by ring
        rw [this, hodd]
      rw [h3]
      calc -g (b - a) = -(g b - g a) := by
            congr 1; rw [h1]; abel
        _ = g a - g b := by abel
    · have hab : a = b := algReal_ext heq
      subst hab; simp [hzero]
    · have hab : 0 < ((a - b : AlgReal) : ℝ) := by rw [coe_sub_alg]; linarith
      have h1 := hpos (a - b) b hab hb
      have h2 : (a - b) + b = a := by ring
      rw [h2] at h1
      rw [h1]; abel
  intro a b
  rcases lt_trichotomy (a : ℝ) 0 with ha | ha | ha
  · rcases lt_trichotomy (b : ℝ) 0 with hb | hb | hb
    · have h1 := hpos (-a) (-b) (by simp; linarith) (by simp; linarith)
      have h2 : -(a + b) = -a + -b := by ring
      have h3 : g (a + b) = -g (-(a + b)) := by rw [hodd, neg_neg]
      rw [h3, h2, h1, hodd, hodd]; abel
    · have hb0 : b = 0 := algReal_ext hb
      subst hb0; simp [hzero]
    · have h1 := hpos_sub b (-a) hb (by simp; linarith)
      have h2 : b - -a = a + b := by ring
      rw [h2, hodd] at h1
      rw [h1]; abel
  · have ha0 : a = 0 := algReal_ext ha
    subst ha0; simp [hzero]
  · rcases lt_trichotomy (b : ℝ) 0 with hb | hb | hb
    · have h1 := hpos_sub a (-b) ha (by simp; linarith)
      have h2 : a - -b = a + b := by ring
      rw [h2, hodd] at h1
      rw [h1]; abel
    · have hb0 : b = 0 := algReal_ext hb
      subst hb0; simp [hzero]
    · exact hpos a b ha hb

private lemma jkt_thm2 {X : Type} [AddCommGroup X] [Module AlgReal X]
    (F : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) → X)
    (hF_sym : ∀ a b ha hb, F a b ha hb = F b a hb ha)
    (hF_coc : ∀ a b c ha hb hc,
      F a b ha hb + F (a + b) c (add_pos_alg ha hb) hc =
        F a (b + c) ha (add_pos_alg hb hc) + F b c hb hc)
    (hF_hom : ∀ c a b hc ha hb,
      F (c * a) (c * b) (mul_pos_alg hc ha) (mul_pos_alg hc hb) = c • F a b ha hb) :
    ∃ lam : AlgReal → X,
      (∀ a b, lam (a * b) = a • lam b + b • lam a) ∧
      (∀ a b ha hb, F a b ha hb = lam a + lam b - lam (a + b)) := by
  let PosA := { a : AlgReal // 0 < (a : ℝ) }
  let padd : PosA → PosA → PosA := fun a b => ⟨a.1 + b.1, add_pos_alg a.2 b.2⟩
  obtain ⟨f0_pos, hf0_pos⟩ := jkt_thm1 padd
    (fun a b => Subtype.ext (add_comm a.1 b.1))
    (fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1))
    (fun a b c h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)))
    ⟨1, by norm_num⟩
    (fun a b => F a.1 b.1 a.2 b.2)
    (fun a b => hF_sym a.1 b.1 a.2 b.2)
    (fun a b c => hF_coc a.1 b.1 c.1 a.2 b.2 c.2)
  let f0 : AlgReal → X := fun a =>
    if ha : 0 < (a : ℝ) then f0_pos ⟨a, ha⟩
    else if ha' : (a : ℝ) < 0 then -f0_pos ⟨-a, by simp; linarith⟩
    else 0
  have hf0_pos_eq : ∀ (a : AlgReal) (ha : 0 < (a : ℝ)), f0 a = f0_pos ⟨a, ha⟩ := by
    intro a ha; simp [f0, ha]
  have hf0_zero : f0 0 = 0 := by simp [f0]
  have hf0_odd : ∀ a : AlgReal, f0 (-a) = -f0 a := by
    intro a
    rcases lt_trichotomy (a : ℝ) 0 with ha | ha | ha
    · have hna : 0 < ((-a : AlgReal) : ℝ) := by simp; linarith
      have hnot : ¬ (0 < (a : ℝ)) := by linarith
      simp [f0, hna, hnot, ha]
    · have ha0 : a = 0 := algReal_ext ha
      subst ha0; simp [hf0_zero]
    · have hna : ((-a : AlgReal) : ℝ) < 0 := by simp; linarith
      have hnot : ¬ (0 < ((-a : AlgReal) : ℝ)) := by linarith
      simp only [f0, hnot, ↓reduceDIte, hna, ha, neg_neg]
  have hf0_F : ∀ a b ha hb, F a b ha hb = f0 a + f0 b - f0 (a + b) := by
    intro a b ha hb
    rw [hf0_pos_eq a ha, hf0_pos_eq b hb, hf0_pos_eq (a + b) (add_pos_alg ha hb)]
    exact hf0_pos ⟨a, ha⟩ ⟨b, hb⟩
  have hg_add : ∀ c a b : AlgReal,
      (f0 (c * (a + b)) - c • f0 (a + b)) =
        (f0 (c * a) - c • f0 a) + (f0 (c * b) - c • f0 b) := by
    intro c
    let g : AlgReal → X := fun a => f0 (c * a) - c • f0 a
    have hg_odd : ∀ a, g (-a) = -g a := by
      intro a; dsimp only [g]; rw [mul_neg, hf0_odd, hf0_odd, smul_neg]; abel
    have hg_zero : g 0 = 0 := by dsimp only [g]; simp [hf0_zero]
    rcases lt_trichotomy (c : ℝ) 0 with hc | hc | hc
    · have hnc : 0 < ((-c : AlgReal) : ℝ) := by simp only [IntermediateField.coe_neg]; linarith
      have hpos : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) → g (a + b) = g a + g b := by
        intro a b ha hb
        have hF := hF_hom (-c) a b hnc ha hb
        rw [hf0_F, hf0_F] at hF
        have hca : (-c) * a = -(c * a) := by ring
        have hcb : (-c) * b = -(c * b) := by ring
        have hcab : -(c * a) + -(c * b) = -(c * (a + b)) := by ring
        rw [hca, hcb, hcab, hf0_odd, hf0_odd, hf0_odd, neg_smul] at hF
        dsimp only [g]
        rw [smul_sub, smul_add] at hF
        have h0 : (-f0 (c * a) + -f0 (c * b) - -f0 (c * (a + b))) -
            (-(c • f0 a + c • f0 b - c • f0 (a + b))) = 0 := sub_eq_zero.mpr hF
        calc f0 (c * (a + b)) - c • f0 (a + b)
            = (f0 (c * a) - c • f0 a) + (f0 (c * b) - c • f0 b) +
              ((-f0 (c * a) + -f0 (c * b) - -f0 (c * (a + b))) -
               (-(c • f0 a + c • f0 b - c • f0 (a + b)))) := by abel
          _ = (f0 (c * a) - c • f0 a) + (f0 (c * b) - c • f0 b) := by
              rw [h0, add_zero]
      exact odd_add_on_pos g hg_odd hg_zero hpos
    · have hc0 : c = 0 := algReal_ext hc
      subst hc0; intro a b; simp [hf0_zero]
    · have hpos : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) → g (a + b) = g a + g b := by
        intro a b ha hb
        have hF := hF_hom c a b hc ha hb
        rw [hf0_F, hf0_F] at hF
        have hcab : c * a + c * b = c * (a + b) := by ring
        rw [hcab, smul_sub, smul_add] at hF
        dsimp only [g]
        calc f0 (c * (a + b)) - c • f0 (a + b)
            = (f0 (c * a) - c • f0 a) + (f0 (c * b) - c • f0 b) -
              ((f0 (c * a) + f0 (c * b) - f0 (c * (a + b))) -
               (c • f0 a + c • f0 b - c • f0 (a + b))) := by abel
          _ = (f0 (c * a) - c • f0 a) + (f0 (c * b) - c • f0 b) := by
              rw [hF, sub_self, sub_zero]
      exact odd_add_on_pos g hg_odd hg_zero hpos
  let G : AlgReal → AlgReal → X := fun a b => a • f0 b + b • f0 a - f0 (a * b)
  have hG_sym : ∀ a b, G a b = G b a := by
    intro a b; dsimp only [G]; rw [mul_comm, add_comm (a • f0 b)]
  have hG_add_left : ∀ a1 a2 b, G (a1 + a2) b = G a1 b + G a2 b := by
    intro a1 a2 b
    dsimp only [G]
    have h1 := hg_add b a1 a2
    rw [mul_comm b (a1 + a2), mul_comm b a1, mul_comm b a2] at h1
    rw [add_smul]
    calc a1 • f0 b + a2 • f0 b + b • f0 (a1 + a2) - f0 ((a1 + a2) * b)
        = a1 • f0 b + a2 • f0 b - (f0 ((a1 + a2) * b) - b • f0 (a1 + a2)) := by abel
      _ = a1 • f0 b + a2 • f0 b - ((f0 (a1 * b) - b • f0 a1) + (f0 (a2 * b) - b • f0 a2)) := by rw [h1]
      _ = _ := by abel
  have hG_add_right : ∀ a b1 b2, G a (b1 + b2) = G a b1 + G a b2 := by
    intro a b1 b2; rw [hG_sym a (b1 + b2), hG_add_left, hG_sym b1 a, hG_sym b2 a]
  have hG_zero_left : ∀ b, G 0 b = 0 := by intro b; simp [G, hf0_zero]
  have hG_zero_right : ∀ a, G a 0 = 0 := by intro a; simp [G, hf0_zero]
  have hG_coc : ∀ a b c, c • G a b + G (a * b) c = a • G b c + G a (b * c) := by
    intro a b c
    dsimp only [G]
    simp only [smul_sub, smul_add, smul_smul, mul_assoc]
    have h1 : c * a = a * c := mul_comm c a
    have h2 : c * b = b * c := mul_comm c b
    rw [h1, h2]
    abel
  have hG_one_right : ∀ a, G a 1 = a • G 1 1 := by
    intro a
    have hc := hG_coc 1 1 a
    simp only [one_mul, mul_one, one_smul] at hc
    rw [hG_sym 1 a] at hc
    have h' : a • G 1 1 = G a 1 := by
      have hc' : a • G 1 1 + G a 1 = G a 1 + G a 1 := hc
      exact add_right_cancel hc'
    exact h'.symm
  have hG_one_left : ∀ b, G 1 b = b • G 1 1 := by
    intro b; rw [hG_sym, hG_one_right]
  have hG_rat_left : ∀ (q : ℚ) (a b : AlgReal), G ((q : AlgReal) * a) b = (q : AlgReal) • G a b := by
    intro q a b
    let φ : AlgReal →+ X := {
      toFun := fun x => G x b
      map_zero' := hG_zero_left b
      map_add' := fun x y => hG_add_left x y b
    }
    have hden_ne : (q.den : AlgReal) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : (q.den : AlgReal) * ((q : AlgReal) * a) = (q.num : AlgReal) * a := by
      rw [← mul_assoc]
      congr 1
      rw [Rat.cast_def]
      field_simp [hden_ne]
    have h1 : (q.den : AlgReal) • G ((q : AlgReal) * a) b = (q.num : AlgReal) • G a b := by
      calc (q.den : AlgReal) • G ((q : AlgReal) * a) b
          = q.den • φ ((q : AlgReal) * a) := Nat.cast_smul_eq_nsmul AlgReal q.den _
        _ = φ (q.den • ((q : AlgReal) * a)) := (φ.map_nsmul _ _).symm
        _ = φ ((q.den : AlgReal) * ((q : AlgReal) * a)) := by rw [nsmul_eq_mul]
        _ = φ ((q.num : AlgReal) * a) := by rw [hq_eq]
        _ = φ (q.num • a) := by rw [zsmul_eq_mul]
        _ = q.num • φ a := φ.map_zsmul _ _
        _ = (q.num : AlgReal) • G a b := (Int.cast_smul_eq_zsmul AlgReal _ _).symm
    have h2 := congrArg ((q.den : AlgReal)⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hden_ne, one_smul] at h2
    rw [h2]
    congr 1
    rw [Rat.cast_def, div_eq_inv_mul]
  have hG_rat_right : ∀ (q : ℚ) (a b : AlgReal), G a ((q : AlgReal) * b) = (q : AlgReal) • G a b := by
    intro q a b; rw [hG_sym, hG_rat_left, hG_sym]
  -- Build commutative Q-algebra SqZero X
  letI : AddCommGroup (SqZero X) := {
    add := fun p q => ⟨p.fst + q.fst, p.snd + q.snd⟩
    zero := ⟨0, 0⟩
    neg := fun p => ⟨-p.fst, -p.snd⟩
    sub := fun p q => ⟨p.fst - q.fst, p.snd - q.snd⟩
    nsmul := fun n p => ⟨n • p.fst, n • p.snd⟩
    zsmul := fun n p => ⟨n • p.fst, n • p.snd⟩
    add_assoc := fun p q r => SqZero.ext (add_assoc _ _ _) (add_assoc _ _ _)
    zero_add := fun p => SqZero.ext (zero_add _) (zero_add _)
    add_zero := fun p => SqZero.ext (add_zero _) (add_zero _)
    nsmul_zero := fun p => SqZero.ext (zero_nsmul _) (zero_nsmul _)
    nsmul_succ := fun n p => SqZero.ext (succ_nsmul _ _) (succ_nsmul _ _)
    zsmul_zero' := fun p => SqZero.ext (zero_zsmul _) (zero_zsmul _)
    zsmul_succ' := fun n p => SqZero.ext (SubNegMonoid.zsmul_succ' n p.fst) (SubNegMonoid.zsmul_succ' n p.snd)
    zsmul_neg' := fun n p => SqZero.ext (SubNegMonoid.zsmul_neg' n p.fst) (SubNegMonoid.zsmul_neg' n p.snd)
    sub_eq_add_neg := fun p q => SqZero.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    neg_add_cancel := fun p => SqZero.ext (neg_add_cancel _) (neg_add_cancel _)
    add_comm := fun p q => SqZero.ext (add_comm _ _) (add_comm _ _)
  }
  letI : CommRing (SqZero X) := {
    (inferInstance : AddCommGroup (SqZero X)) with
    mul := fun p q => ⟨q.snd • p.fst + p.snd • q.fst - G p.snd q.snd, p.snd * q.snd⟩
    one := ⟨G 1 1, 1⟩
    mul_assoc := fun p q r => by
      apply SqZero.ext
      · change r.snd • (q.snd • p.fst + p.snd • q.fst - G p.snd q.snd) +
            (p.snd * q.snd) • r.fst - G (p.snd * q.snd) r.snd =
          (q.snd * r.snd) • p.fst +
            p.snd • (r.snd • q.fst + q.snd • r.fst - G q.snd r.snd) - G p.snd (q.snd * r.snd)
        simp only [smul_sub, smul_add, smul_smul]
        have hc := hG_coc p.snd q.snd r.snd
        have h1 : r.snd * q.snd = q.snd * r.snd := mul_comm _ _
        have h2 : r.snd * p.snd = p.snd * r.snd := mul_comm _ _
        rw [h1, h2]
        calc (q.snd * r.snd) • p.fst + (p.snd * r.snd) • q.fst - r.snd • G p.snd q.snd +
              (p.snd * q.snd) • r.fst - G (p.snd * q.snd) r.snd
            = (q.snd * r.snd) • p.fst + (p.snd * r.snd) • q.fst + (p.snd * q.snd) • r.fst -
              (r.snd • G p.snd q.snd + G (p.snd * q.snd) r.snd) := by abel
          _ = (q.snd * r.snd) • p.fst + (p.snd * r.snd) • q.fst + (p.snd * q.snd) • r.fst -
              (p.snd • G q.snd r.snd + G p.snd (q.snd * r.snd)) := by rw [hc]
          _ = _ := by abel
      · exact mul_assoc _ _ _
    one_mul := fun p => by
      apply SqZero.ext
      · change p.snd • G 1 1 + (1 : AlgReal) • p.fst - G 1 p.snd = p.fst
        rw [hG_one_left p.snd, one_smul, add_comm (p.snd • G 1 1), add_sub_cancel_right]
      · exact one_mul _
    mul_one := fun p => by
      apply SqZero.ext
      · change (1 : AlgReal) • p.fst + p.snd • G 1 1 - G p.snd 1 = p.fst
        rw [hG_one_right p.snd, one_smul, add_sub_cancel_right]
      · exact mul_one _
    left_distrib := fun p q r => by
      apply SqZero.ext
      · change (q.snd + r.snd) • p.fst + p.snd • (q.fst + r.fst) - G p.snd (q.snd + r.snd) =
          (q.snd • p.fst + p.snd • q.fst - G p.snd q.snd) +
            (r.snd • p.fst + p.snd • r.fst - G p.snd r.snd)
        rw [add_smul, smul_add, hG_add_right]; abel
      · exact left_distrib _ _ _
    right_distrib := fun p q r => by
      apply SqZero.ext
      · change r.snd • (p.fst + q.fst) + (p.snd + q.snd) • r.fst - G (p.snd + q.snd) r.snd =
          (r.snd • p.fst + p.snd • r.fst - G p.snd r.snd) +
            (r.snd • q.fst + q.snd • r.fst - G q.snd r.snd)
        rw [smul_add, add_smul, hG_add_left]; abel
      · exact right_distrib _ _ _
    zero_mul := fun p => by
      apply SqZero.ext
      · change p.snd • (0 : X) + (0 : AlgReal) • p.fst - G 0 p.snd = 0
        simp [hG_zero_left]
      · exact zero_mul _
    mul_zero := fun p => by
      apply SqZero.ext
      · change (0 : AlgReal) • p.fst + p.snd • (0 : X) - G p.snd 0 = 0
        simp [hG_zero_right]
      · exact mul_zero _
    mul_comm := fun p q => by
      apply SqZero.ext
      · change q.snd • p.fst + p.snd • q.fst - G p.snd q.snd =
          p.snd • q.fst + q.snd • p.fst - G q.snd p.snd
        rw [hG_sym, add_comm (q.snd • p.fst)]
      · exact mul_comm _ _
  }
  let algHomQ : ℚ →+* SqZero X := {
    toFun := fun q => ⟨(q : AlgReal) • G 1 1, (q : AlgReal)⟩
    map_one' := by
      apply SqZero.ext
      · change ((1 : ℚ) : AlgReal) • G 1 1 = G 1 1; simp
      · change ((1 : ℚ) : AlgReal) = 1; simp
    map_mul' := fun q1 q2 => by
      apply SqZero.ext
      · change ((q1 * q2 : ℚ) : AlgReal) • G 1 1 =
          (q2 : AlgReal) • ((q1 : AlgReal) • G 1 1) +
            (q1 : AlgReal) • ((q2 : AlgReal) • G 1 1) - G (q1 : AlgReal) (q2 : AlgReal)
        have hGqq : G (q1 : AlgReal) (q2 : AlgReal) = ((q1 : AlgReal) * (q2 : AlgReal)) • G 1 1 := by
          have := hG_rat_left q1 1 (q2 : AlgReal)
          rw [mul_one, hG_one_left, smul_smul] at this
          exact this
        rw [hGqq, smul_smul, smul_smul, mul_comm (q2 : AlgReal) (q1 : AlgReal), Rat.cast_mul]
        abel
      · change ((q1 * q2 : ℚ) : AlgReal) = (q1 : AlgReal) * (q2 : AlgReal); simp
    map_zero' := by
      apply SqZero.ext
      · change ((0 : ℚ) : AlgReal) • G 1 1 = 0; simp
      · change ((0 : ℚ) : AlgReal) = 0; simp
    map_add' := fun q1 q2 => by
      apply SqZero.ext
      · change ((q1 + q2 : ℚ) : AlgReal) • G 1 1 = (q1 : AlgReal) • G 1 1 + (q2 : AlgReal) • G 1 1
        rw [Rat.cast_add, add_smul]
      · change ((q1 + q2 : ℚ) : AlgReal) = (q1 : AlgReal) + (q2 : AlgReal); simp
  }
  letI : Algebra ℚ (SqZero X) := algHomQ.toAlgebra
  let π : SqZero X →ₐ[ℚ] AlgReal := {
    toFun := SqZero.snd
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl
  }
  have hmul_eps : ∀ (r : SqZero X) (x : X), r * (⟨x, 0⟩ : SqZero X) = ⟨r.snd • x, 0⟩ := by
    intro r x
    apply SqZero.ext
    · change (0 : AlgReal) • r.fst + r.snd • x - G r.snd 0 = r.snd • x
      simp [hG_zero_right]
    · change r.snd * 0 = 0; ring
  have heps_mul_eps : ∀ (x y : X), (⟨x, 0⟩ : SqZero X) * ⟨y, 0⟩ = 0 := by
    intro x y; rw [hmul_eps]
    apply SqZero.ext
    · change (0 : AlgReal) • y = 0; simp
    · rfl
  have haeval_snd : ∀ (p : Polynomial ℚ) (r : SqZero X),
      (Polynomial.aeval r p).snd = Polynomial.aeval r.snd p := by
    intro p r
    change π (Polynomial.aeval r p) = Polynomial.aeval (π r) p
    exact (Polynomial.aeval_algHom_apply π r p).symm
  have haeval_taylor : ∀ (p : Polynomial ℚ) (r : SqZero X) (x : X),
      Polynomial.aeval (r + ⟨x, 0⟩) p =
        Polynomial.aeval r p + ⟨(Polynomial.aeval r.snd p.derivative) • x, 0⟩ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro r x
      rw [map_add, map_add, Polynomial.derivative_add, map_add, add_smul, ihp, ihq]
      apply SqZero.ext
      · change (Polynomial.aeval r p).fst + (Polynomial.aeval r.snd p.derivative) • x +
            ((Polynomial.aeval r q).fst + (Polynomial.aeval r.snd q.derivative) • x) =
          (Polynomial.aeval r p).fst + (Polynomial.aeval r q).fst +
            ((Polynomial.aeval r.snd p.derivative) • x + (Polynomial.aeval r.snd q.derivative) • x)
        abel
      · change (Polynomial.aeval r p).snd + 0 + ((Polynomial.aeval r q).snd + 0) =
          (Polynomial.aeval r p).snd + (Polynomial.aeval r q).snd + 0
        ring
    | monomial n q =>
      intro r x
      have hpow : ∀ k : ℕ, (r + ⟨x, 0⟩) ^ k = r ^ k + ⟨((k : AlgReal) * r.snd ^ (k - 1)) • x, 0⟩ := by
        intro k
        induction k with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_mul, zero_smul]
          apply SqZero.ext
          · change (1 : SqZero X).fst = (1 : SqZero X).fst + 0; rw [add_zero]
          · change (1 : SqZero X).snd = (1 : SqZero X).snd + 0; rw [add_zero]
        | succ k ih =>
          rw [pow_succ, ih, pow_succ, add_mul, mul_add, mul_add, heps_mul_eps, add_zero]
          have h1 : (⟨((k : AlgReal) * r.snd ^ (k - 1)) • x, 0⟩ : SqZero X) * r =
              ⟨r.snd • (((k : AlgReal) * r.snd ^ (k - 1)) • x), 0⟩ := by
            rw [mul_comm, hmul_eps]
          have h2 : r ^ k * (⟨x, 0⟩ : SqZero X) = ⟨(r ^ k).snd • x, 0⟩ := hmul_eps _ _
          have hsnd : (r ^ k).snd = r.snd ^ k := map_pow π r k
          rw [h1, h2, hsnd, smul_smul]
          apply SqZero.ext
          · change ((r ^ k * r).fst + r.snd ^ k • x) +
                (r.snd * ((k : AlgReal) * r.snd ^ (k - 1))) • x =
              (r ^ k * r).fst + (((k + 1 : ℕ) : AlgReal) * r.snd ^ k) • x
            cases k with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel]
              have hcoeff : r.snd ^ (m + 1) + r.snd * (((m + 1 : ℕ) : AlgReal) * r.snd ^ m) =
                  (((m + 1 + 1 : ℕ) : AlgReal) * r.snd ^ (m + 1)) := by
                push_cast; ring
              rw [add_assoc, ← add_smul, hcoeff]
          · change ((r ^ k * r).snd + 0) + 0 = (r ^ k * r).snd + 0; ring
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
      rw [hpow n, mul_add, hmul_eps]
      have hqsnd : (algebraMap ℚ (SqZero X) q).snd = (q : AlgReal) := rfl
      rw [hqsnd, smul_smul]
      congr 1
      apply SqZero.ext
      · simp only [Polynomial.aeval_monomial, map_mul, map_natCast, eq_ratCast]
        change ((q : AlgReal) * ((n : AlgReal) * r.snd ^ (n - 1))) • x =
          ((q : AlgReal) * (n : AlgReal) * r.snd ^ (n - 1)) • x
        rw [mul_assoc]
      · rfl
  -- Unique Hensel lift s : AlgReal → SqZero X
  have hs_exists : ∀ a : AlgReal, ∃! r : SqZero X,
      r.snd = a ∧ Polynomial.aeval r (minpoly ℚ a) = 0 := by
    intro a
    let p := minpoly ℚ a
    have hint : IsIntegral ℚ a := algReal_isIntegral a
    have hsep : p.Separable := (minpoly.irreducible hint).separable
    have hderiv : Polynomial.aeval a p.derivative ≠ 0 :=
      hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
    let r0 : SqZero X := ⟨0, a⟩
    let d : X := -((Polynomial.aeval a p.derivative)⁻¹ • (Polynomial.aeval r0 p).fst)
    refine ⟨r0 + ⟨d, 0⟩, ⟨?_, ?_⟩, ?_⟩
    · change a + 0 = a; ring
    · rw [haeval_taylor p r0 d]
      apply SqZero.ext
      · change (Polynomial.aeval r0 p).fst + (Polynomial.aeval a p.derivative) • d = 0
        dsimp only [d]
        rw [smul_neg, smul_smul, mul_inv_cancel₀ hderiv, one_smul, add_neg_cancel]
      · change (Polynomial.aeval r0 p).snd + 0 = 0
        rw [haeval_snd, add_zero]
        exact minpoly.aeval ℚ a
    · rintro r ⟨hr_snd, hr_root⟩
      let diff : X := r.fst - (r0 + ⟨d, 0⟩).fst
      have hreq : r = (r0 + ⟨d, 0⟩) + ⟨diff, 0⟩ := by
        apply SqZero.ext
        · change r.fst = (r0 + ⟨d, 0⟩).fst + (r.fst - (r0 + ⟨d, 0⟩).fst); abel
        · change r.snd = a + 0 + 0; rw [hr_snd]; ring
      have hroot1 : Polynomial.aeval (r0 + ⟨d, 0⟩) p = 0 := by
        rw [haeval_taylor p r0 d]
        apply SqZero.ext
        · change (Polynomial.aeval r0 p).fst + (Polynomial.aeval a p.derivative) • d = 0
          dsimp only [d]
          rw [smul_neg, smul_smul, mul_inv_cancel₀ hderiv, one_smul, add_neg_cancel]
        · change (Polynomial.aeval r0 p).snd + 0 = 0
          rw [haeval_snd, add_zero]
          exact minpoly.aeval ℚ a
      rw [hreq, haeval_taylor, hroot1, zero_add] at hr_root
      have h1 : (Polynomial.aeval (r0 + ⟨d, 0⟩).snd p.derivative) • diff = 0 :=
        congrArg SqZero.fst hr_root
      have hsnd' : (r0 + ⟨d, 0⟩).snd = a := by change a + 0 = a; ring
      rw [hsnd'] at h1
      have hdiff0 : diff = 0 := by
        have := congrArg ((Polynomial.aeval a p.derivative)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hderiv, one_smul, smul_zero] at this
        exact this
      rw [hreq, hdiff0]
      apply SqZero.ext
      · change (r0 + ⟨d, 0⟩).fst + 0 = (r0 + ⟨d, 0⟩).fst; rw [add_zero]
      · change (r0 + ⟨d, 0⟩).snd + 0 = (r0 + ⟨d, 0⟩).snd; rw [add_zero]
  let s : AlgReal → SqZero X := fun a => Classical.choose (hs_exists a)
  have hs_spec : ∀ a, (s a).snd = a ∧ Polynomial.aeval (s a) (minpoly ℚ a) = 0 :=
    fun a => (Classical.choose_spec (hs_exists a)).1
  have hs_uniq : ∀ a r, r.snd = a → Polynomial.aeval r (minpoly ℚ a) = 0 → r = s a :=
    fun a r h1 h2 => (Classical.choose_spec (hs_exists a)).2 r ⟨h1, h2⟩
  -- Prove s preserves + and * via Primitive Element Theorem on Q(a, b)
  have hs_hom : ∀ a b : AlgReal, s (a + b) = s a + s b ∧ s (a * b) = s a * s b := by
    intro a b
    let L : IntermediateField ℚ AlgReal := IntermediateField.adjoin ℚ ({a, b} : Set AlgReal)
    have hfin_set : ({a, b} : Set AlgReal).Finite := Set.toFinite _
    haveI : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => algReal_isIntegral x)
    haveI : Algebra.IsSeparable ℚ L := inferInstance
    obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
    have hθ_int : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
    let e : AdjoinRoot (minpoly ℚ θ) ≃ₐ[ℚ] L :=
      (IntermediateField.adjoinRootEquivAdjoin ℚ hθ_int).trans
        ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
    have hmin_eq : minpoly ℚ θ = minpoly ℚ (θ : AlgReal) :=
      (minpoly.algHom_eq L.val L.val.injective θ).symm
    have hroot : Polynomial.aeval (s (θ : AlgReal)) (minpoly ℚ θ) = 0 := by
      rw [hmin_eq]; exact (hs_spec _).2
    let φ0 : AdjoinRoot (minpoly ℚ θ) →ₐ[ℚ] SqZero X :=
      AdjoinRoot.liftAlgHom (minpoly ℚ θ) (Algebra.ofId ℚ (SqZero X)) (s (θ : AlgReal)) hroot
    let φ : L →ₐ[ℚ] SqZero X := φ0.comp e.symm.toAlgHom
    have heθ : e (AdjoinRoot.root (minpoly ℚ θ)) = θ := by
      dsimp only [e, AlgEquiv.trans_apply]
      rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
    have hφ_θ : φ θ = s (θ : AlgReal) := by
      change φ0 (e.symm θ) = s (θ : AlgReal)
      have heθ' : e.symm θ = AdjoinRoot.root (minpoly ℚ θ) := e.symm_apply_eq.mpr heθ.symm
      rw [heθ']
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    have hπφ : π.comp φ = L.val := by
      have hcomp : (π.comp φ).comp e.toAlgHom = L.val.comp e.toAlgHom := by
        apply AdjoinRoot.algHom_ext
        change π (φ (e (AdjoinRoot.root (minpoly ℚ θ)))) = L.val (e (AdjoinRoot.root (minpoly ℚ θ)))
        rw [heθ, hφ_θ]
        exact (hs_spec _).1
      apply AlgHom.ext
      intro y
      have hy := AlgHom.congr_fun hcomp (e.symm y)
      change π (φ (e (e.symm y))) = L.val (e (e.symm y)) at hy
      rw [e.apply_symm_apply] at hy
      exact hy
    have hφ_eq_s : ∀ y : L, φ y = s (y : AlgReal) := by
      intro y
      apply hs_uniq (y : AlgReal) (φ y)
      · exact AlgHom.congr_fun hπφ y
      · have hmy : minpoly ℚ (y : AlgReal) = minpoly ℚ y :=
          minpoly.algHom_eq L.val L.val.injective y
        rw [hmy, Polynomial.aeval_algHom_apply φ y (minpoly ℚ y), minpoly.aeval ℚ y, map_zero]
    let ya : L := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    let yb : L := ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    constructor
    · have := hφ_eq_s (ya + yb)
      rw [map_add, hφ_eq_s ya, hφ_eq_s yb] at this
      exact this.symm
    · have := hφ_eq_s (ya * yb)
      rw [map_mul, hφ_eq_s ya, hφ_eq_s yb] at this
      exact this.symm
  let h : AlgReal → X := fun a => (s a).fst
  have hh_add : ∀ a b, h (a + b) = h a + h b := fun a b => congrArg SqZero.fst (hs_hom a b).1
  have hh_mul : ∀ a b, h (a * b) = b • h a + a • h b - G a b := by
    intro a b
    have hm := congrArg SqZero.fst (hs_hom a b).2
    change h (a * b) = (s b).snd • h a + (s a).snd • h b - G (s a).snd (s b).snd at hm
    rw [(hs_spec a).1, (hs_spec b).1] at hm
    exact hm
  let lam : AlgReal → X := fun a => f0 a - h a
  refine ⟨lam, ?_, ?_⟩
  · intro a b
    dsimp only [lam]
    rw [hh_mul a b]
    dsimp only [G]
    rw [smul_sub, smul_sub]
    abel
  · intro a b ha hb
    dsimp only [lam]
    rw [hh_add a b, hf0_F a b ha hb]
    abel

/-! ### Section 5: S1_K group law, AngleModPi extension, and DehnSpace left inverse -/

private structure S1K where
  x : AlgReal
  y : AlgReal
  hsq : x ^ 2 + y ^ 2 = 1

private lemma S1K.ext {z1 z2 : S1K} (hx : z1.x = z2.x) (hy : z1.y = z2.y) : z1 = z2 := by
  cases z1; cases z2; congr

private noncomputable def S1K.mul (z1 z2 : S1K) : S1K :=
  ⟨z1.x * z2.x - z1.y * z2.y, z1.x * z2.y + z1.y * z2.x, by
    have h1 := z1.hsq; have h2 := z2.hsq
    linear_combination (z2.x ^ 2 + z2.y ^ 2) * h1 + h2⟩

private noncomputable def S1K.inv (z : S1K) : S1K :=
  ⟨z.x, -z.y, by linear_combination z.hsq⟩

private noncomputable def S1K.negZ (z : S1K) : S1K :=
  ⟨-z.x, -z.y, by linear_combination z.hsq⟩

private lemma S1K.x_lt_one_of_y_ne_zero (z : S1K) (hy : (z.y : ℝ) ≠ 0) :
    -1 < (z.x : ℝ) ∧ (z.x : ℝ) < 1 := by
  have hsqR : (z.x : ℝ) ^ 2 + (z.y : ℝ) ^ 2 = 1 := by
    have := congrArg Subtype.val z.hsq
    simpa using this
  have hy2 : 0 < (z.y : ℝ) ^ 2 := sq_pos_of_ne_zero hy
  constructor <;> nlinarith

private lemma half_sub_pos (z : S1K) (hy : (z.y : ℝ) ≠ 0) :
    0 < (((1 - z.x) / 2 : AlgReal) : ℝ) := by
  have ⟨_, h2⟩ := z.x_lt_one_of_y_ne_zero hy
  rw [coe_div_alg, coe_sub_alg, coe_one_alg, coe_two_alg]
  linarith

private lemma half_sub_lt_one (z : S1K) (hy : (z.y : ℝ) ≠ 0) :
    (((1 - z.x) / 2 : AlgReal) : ℝ) < 1 := by
  have ⟨h1, _⟩ := z.x_lt_one_of_y_ne_zero hy
  rw [coe_div_alg, coe_sub_alg, coe_one_alg, coe_two_alg]
  linarith

private lemma s1k_pos_triple (z1 z2 : S1K)
    (hy1 : 0 < (z1.y : ℝ)) (hy2 : 0 < (z2.y : ℝ)) (hy3 : 0 < ((S1K.mul z1 z2).y : ℝ)) :
    ∃ (a b c : AlgReal) (_ : 0 < (a : ℝ)) (_ : 0 < (b : ℝ)) (_ : 0 < (c : ℝ)),
      b * c / ((a + b) * (a + c)) = (1 - z1.x) / 2 ∧
      c * a / ((b + c) * (b + a)) = (1 - z2.x) / 2 ∧
      a * b / ((c + a) * (c + b)) = 1 - (1 - (S1K.mul z1 z2).x) / 2 := by
  have hsq1 : (z1.x : ℝ) ^ 2 + (z1.y : ℝ) ^ 2 = 1 := by
    have := congrArg Subtype.val z1.hsq; simpa using this
  have hsq2 : (z2.x : ℝ) ^ 2 + (z2.y : ℝ) ^ 2 = 1 := by
    have := congrArg Subtype.val z2.hsq; simpa using this
  have hx1_lt := z1.x_lt_one_of_y_ne_zero (ne_of_gt hy1)
  have hx2_lt := z2.x_lt_one_of_y_ne_zero (ne_of_gt hy2)
  have hy3' : 0 < (z1.x : ℝ) * (z2.y : ℝ) + (z1.y : ℝ) * (z2.x : ℝ) := by
    simpa [S1K.mul] using hy3
  have hx12_pos : 0 < (z1.x : ℝ) + (z2.x : ℝ) := by
    by_contra hle; push_neg at hle
    have hprod : (z1.x : ℝ) * (z2.y : ℝ) + (z1.y : ℝ) * (z2.x : ℝ) ≤ 0 := by
      by_cases hx1 : 0 ≤ (z1.x : ℝ)
      · have hx2 : (z2.x : ℝ) ≤ -(z1.x : ℝ) := by linarith
        have h1 : (z1.x : ℝ) ^ 2 ≤ (z2.x : ℝ) ^ 2 := by nlinarith
        have h2 : (z2.y : ℝ) ^ 2 ≤ (z1.y : ℝ) ^ 2 := by linarith
        have h3 : (z2.y : ℝ) ≤ (z1.y : ℝ) := by nlinarith
        nlinarith
      · by_cases hx2 : 0 ≤ (z2.x : ℝ)
        · have h1 : (z2.x : ℝ) ^ 2 ≤ (z1.x : ℝ) ^ 2 := by nlinarith
          have h2 : (z1.y : ℝ) ^ 2 ≤ (z2.y : ℝ) ^ 2 := by linarith
          have h3 : (z1.y : ℝ) ≤ (z2.y : ℝ) := by nlinarith
          nlinarith
        · nlinarith
    linarith
  let t1 : AlgReal := z1.y / (1 + z1.x)
  let t2 : AlgReal := z2.y / (1 + z2.x)
  have h1x1 : 0 < 1 + (z1.x : ℝ) := by linarith
  have h1x2 : 0 < 1 + (z2.x : ℝ) := by linarith
  have ht1_pos : 0 < (t1 : ℝ) := by
    simp only [t1, coe_div_alg, coe_add_alg, coe_one_alg]
    exact div_pos hy1 h1x1
  have ht2_pos : 0 < (t2 : ℝ) := by
    simp only [t2, coe_div_alg, coe_add_alg, coe_one_alg]
    exact div_pos hy2 h1x2
  have ht12_lt : (t1 : ℝ) * (t2 : ℝ) < 1 := by
    simp only [t1, t2, coe_div_alg, coe_add_alg, coe_one_alg]
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    have hdiff : ((1 + (z1.x : ℝ)) * (1 + (z2.x : ℝ))) ^ 2 - ((z1.y : ℝ) * (z2.y : ℝ)) ^ 2 =
        2 * (1 + (z1.x : ℝ)) * (1 + (z2.x : ℝ)) * ((z1.x : ℝ) + (z2.x : ℝ)) := by
      have hy1sq : (z1.y : ℝ) ^ 2 = 1 - (z1.x : ℝ) ^ 2 := by linarith
      have hy2sq : (z2.y : ℝ) ^ 2 = 1 - (z2.x : ℝ) ^ 2 := by linarith
      calc ((1 + (z1.x : ℝ)) * (1 + (z2.x : ℝ))) ^ 2 - ((z1.y : ℝ) * (z2.y : ℝ)) ^ 2
          = (1 + (z1.x : ℝ)) ^ 2 * (1 + (z2.x : ℝ)) ^ 2 - (z1.y : ℝ) ^ 2 * (z2.y : ℝ) ^ 2 := by ring
        _ = (1 + (z1.x : ℝ)) ^ 2 * (1 + (z2.x : ℝ)) ^ 2 - (1 - (z1.x : ℝ) ^ 2) * (1 - (z2.x : ℝ) ^ 2) := by
            rw [hy1sq, hy2sq]
        _ = 2 * (1 + (z1.x : ℝ)) * (1 + (z2.x : ℝ)) * ((z1.x : ℝ) + (z2.x : ℝ)) := by ring
    have hpos_d : 0 < ((1 + (z1.x : ℝ)) * (1 + (z2.x : ℝ))) ^ 2 - ((z1.y : ℝ) * (z2.y : ℝ)) ^ 2 := by
      rw [hdiff]; positivity
    nlinarith
  let t3 : AlgReal := (1 - t1 * t2) / (t1 + t2)
  have ht3_pos : 0 < (t3 : ℝ) := by
    simp only [t3, coe_div_alg, coe_sub_alg, coe_one_alg, coe_mul_alg, coe_add_alg]
    exact div_pos (by linarith) (by linarith)
  let a : AlgReal := t2 * t3
  let b : AlgReal := t3 * t1
  let c : AlgReal := t1 * t2
  have ha : 0 < (a : ℝ) := mul_pos_alg ht2_pos ht3_pos
  have hb : 0 < (b : ℝ) := mul_pos_alg ht3_pos ht1_pos
  have hc : 0 < (c : ℝ) := mul_pos_alg ht1_pos ht2_pos
  have h1x1' : (1 + (z1.x : ℝ)) ≠ 0 := by linarith
  have h1x2' : (1 + (z2.x : ℝ)) ≠ 0 := by linarith
  have ht12' : (t1 : ℝ) + (t2 : ℝ) ≠ 0 := by linarith
  have hsum1 : (a : ℝ) + (b : ℝ) + (c : ℝ) = 1 := by
    simp only [a, b, c, t3, coe_mul_alg, coe_add_alg, coe_div_alg, coe_sub_alg, coe_one_alg]
    field_simp [ht12']; ring
  refine ⟨a, b, c, ha, hb, hc, ?_, ?_, ?_⟩
  · apply algReal_ext
    have hstep : (b : ℝ) * (c : ℝ) / (((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (c : ℝ))) =
        (t1 : ℝ) ^ 2 / (1 + (t1 : ℝ) ^ 2) := by
      have habc : ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (c : ℝ)) =
          (a : ℝ) * ((a : ℝ) + (b : ℝ) + (c : ℝ)) + (b : ℝ) * (c : ℝ) := by ring
      rw [habc, hsum1, mul_one]
      simp only [a, b, c, coe_mul_alg]
      have hpos1 : (t2 : ℝ) * (t3 : ℝ) + (t3 : ℝ) * (t1 : ℝ) * ((t1 : ℝ) * (t2 : ℝ)) ≠ 0 := by positivity
      have hpos2 : 1 + (t1 : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hpos1, hpos2]
    have hstep2 : (t1 : ℝ) ^ 2 / (1 + (t1 : ℝ) ^ 2) = (1 - (z1.x : ℝ)) / 2 := by
      simp only [t1, coe_div_alg, coe_add_alg, coe_one_alg]
      have hden : (1 + (z1.x : ℝ)) ^ 2 + (z1.y : ℝ) ^ 2 = 2 * (1 + (z1.x : ℝ)) := by linarith
      have hnum : (z1.y : ℝ) ^ 2 = (1 - (z1.x : ℝ)) * (1 + (z1.x : ℝ)) := by linarith
      field_simp [h1x1']
      rw [hden, hnum]; ring
    simpa only [coe_div_alg, coe_mul_alg, coe_add_alg, coe_sub_alg, coe_one_alg,
      coe_two_alg] using hstep.trans hstep2
  · apply algReal_ext
    have hstep : (c : ℝ) * (a : ℝ) / (((b : ℝ) + (c : ℝ)) * ((b : ℝ) + (a : ℝ))) =
        (t2 : ℝ) ^ 2 / (1 + (t2 : ℝ) ^ 2) := by
      have habc : ((b : ℝ) + (c : ℝ)) * ((b : ℝ) + (a : ℝ)) =
          (b : ℝ) * ((a : ℝ) + (b : ℝ) + (c : ℝ)) + (c : ℝ) * (a : ℝ) := by ring
      rw [habc, hsum1, mul_one]
      simp only [a, b, c, coe_mul_alg]
      have hpos1 : (t3 : ℝ) * (t1 : ℝ) + (t1 : ℝ) * (t2 : ℝ) * ((t2 : ℝ) * (t3 : ℝ)) ≠ 0 := by positivity
      have hpos2 : 1 + (t2 : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hpos1, hpos2]
    have hstep2 : (t2 : ℝ) ^ 2 / (1 + (t2 : ℝ) ^ 2) = (1 - (z2.x : ℝ)) / 2 := by
      simp only [t2, coe_div_alg, coe_add_alg, coe_one_alg]
      have hden : (1 + (z2.x : ℝ)) ^ 2 + (z2.y : ℝ) ^ 2 = 2 * (1 + (z2.x : ℝ)) := by linarith
      have hnum : (z2.y : ℝ) ^ 2 = (1 - (z2.x : ℝ)) * (1 + (z2.x : ℝ)) := by linarith
      field_simp [h1x2']
      rw [hden, hnum]; ring
    simpa only [coe_div_alg, coe_mul_alg, coe_add_alg, coe_sub_alg, coe_one_alg,
      coe_two_alg] using hstep.trans hstep2
  · apply algReal_ext
    have hstep : (a : ℝ) * (b : ℝ) / (((c : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ))) =
        (t3 : ℝ) ^ 2 / (1 + (t3 : ℝ) ^ 2) := by
      have habc : ((c : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ)) =
          (c : ℝ) * ((a : ℝ) + (b : ℝ) + (c : ℝ)) + (a : ℝ) * (b : ℝ) := by ring
      rw [habc, hsum1, mul_one]
      simp only [a, b, c, coe_mul_alg]
      have hpos1 : (t1 : ℝ) * (t2 : ℝ) + (t2 : ℝ) * (t3 : ℝ) * ((t3 : ℝ) * (t1 : ℝ)) ≠ 0 := by positivity
      have hpos2 : 1 + (t3 : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hpos1, hpos2]
    have hnz1 : 1 + (t1 : ℝ) ^ 2 ≠ 0 := by positivity
    have hnz2 : 1 + (t2 : ℝ) ^ 2 ≠ 0 := by positivity
    have hstep2a : (t3 : ℝ) ^ 2 / (1 + (t3 : ℝ) ^ 2) =
        (1 - (t1 : ℝ) * (t2 : ℝ)) ^ 2 / ((1 + (t1 : ℝ) ^ 2) * (1 + (t2 : ℝ) ^ 2)) := by
      have ht3_val : (t3 : ℝ) = (1 - (t1 : ℝ) * (t2 : ℝ)) / ((t1 : ℝ) + (t2 : ℝ)) := by
        simp only [t3, coe_div_alg, coe_sub_alg, coe_one_alg, coe_mul_alg, coe_add_alg]
      rw [ht3_val]
      have hnz3 : ((t1 : ℝ) + (t2 : ℝ)) ^ 2 + (1 - (t1 : ℝ) * (t2 : ℝ)) ^ 2 ≠ 0 := by positivity
      field_simp [ht12', hnz1, hnz2, hnz3]; ring
    have hstep2b : 1 - (1 - ((z1.x : ℝ) * (z2.x : ℝ) - (z1.y : ℝ) * (z2.y : ℝ))) / 2 =
        (1 - (t1 : ℝ) * (t2 : ℝ)) ^ 2 / ((1 + (t1 : ℝ) ^ 2) * (1 + (t2 : ℝ) ^ 2)) := by
      have hden1 : (1 + (z1.x : ℝ)) ^ 2 + (z1.y : ℝ) ^ 2 = 2 * (1 + (z1.x : ℝ)) := by linarith
      have hden2 : (1 + (z2.x : ℝ)) ^ 2 + (z2.y : ℝ) ^ 2 = 2 * (1 + (z2.x : ℝ)) := by linarith
      have hx1_expr : (z1.x : ℝ) = (1 - (t1 : ℝ) ^ 2) / (1 + (t1 : ℝ) ^ 2) := by
        simp only [t1, coe_div_alg, coe_add_alg, coe_one_alg]
        field_simp [h1x1']
        rw [hden1]; linear_combination hsq1
      have hy1_expr : (z1.y : ℝ) = 2 * (t1 : ℝ) / (1 + (t1 : ℝ) ^ 2) := by
        simp only [t1, coe_div_alg, coe_add_alg, coe_one_alg]
        field_simp [h1x1']
        rw [hden1]
      have hx2_expr : (z2.x : ℝ) = (1 - (t2 : ℝ) ^ 2) / (1 + (t2 : ℝ) ^ 2) := by
        simp only [t2, coe_div_alg, coe_add_alg, coe_one_alg]
        field_simp [h1x2']
        rw [hden2]; linear_combination hsq2
      have hy2_expr : (z2.y : ℝ) = 2 * (t2 : ℝ) / (1 + (t2 : ℝ) ^ 2) := by
        simp only [t2, coe_div_alg, coe_add_alg, coe_one_alg]
        field_simp [h1x2']
        rw [hden2]
      rw [hx1_expr, hy1_expr, hx2_expr, hy2_expr]
      field_simp [hnz1, hnz2]; ring
    simpa only [S1K.mul, coe_div_alg, coe_mul_alg, coe_add_alg, coe_sub_alg, coe_one_alg,
      coe_two_alg] using (hstep.trans hstep2a).trans hstep2b.symm

private lemma build_S1K_hom {X : Type} [AddCommGroup X] [Module AlgReal X]
    (phi0 : ∀ u : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → X)
    (hcomp : ∀ u hu0 hu1, phi0 (1 - u) (by simp; linarith) (by simp; linarith) = -phi0 u hu0 hu1)
    (htri : ∀ a b c : AlgReal, ∀ ha : 0 < (a : ℝ), ∀ hb : 0 < (b : ℝ), ∀ hc : 0 < (c : ℝ),
      phi0 (b * c / ((a + b) * (a + c)))
        (by simp; positivity)
        (by simp; rw [div_lt_one (by positivity)]; nlinarith) +
      phi0 (c * a / ((b + c) * (b + a)))
        (by simp; positivity)
        (by simp; rw [div_lt_one (by positivity)]; nlinarith) +
      phi0 (a * b / ((c + a) * (c + b)))
        (by simp; positivity)
        (by simp; rw [div_lt_one (by positivity)]; nlinarith) = 0) :
    ∃ Φ : S1K → X,
      (∀ z1 z2, Φ (S1K.mul z1 z2) = Φ z1 + Φ z2) ∧
      (∀ u hu0 hu1,
        Φ ⟨1 - 2 * u, 2 * algSqrt (u * (1 - u)) (by simp; nlinarith), by
          apply algReal_ext
          simp only [coe_add_alg, coe_pow_alg, coe_mul_alg, coe_sub_alg, coe_one_alg,
            coe_two_alg, algSqrt_coe]
          have hnn : 0 ≤ (u : ℝ) * (1 - (u : ℝ)) := by nlinarith
          have hsq : Real.sqrt ((u : ℝ) * (1 - (u : ℝ))) ^ 2 = (u : ℝ) * (1 - (u : ℝ)) :=
            Real.sq_sqrt hnn
          nlinarith⟩ = phi0 u hu0 hu1) := by
  let Φ : S1K → X := fun z =>
    if hy : (z.y : ℝ) = 0 then 0
    else if 0 < (z.y : ℝ) then phi0 ((1 - z.x) / 2) (half_sub_pos z hy) (half_sub_lt_one z hy)
    else -phi0 ((1 - z.x) / 2) (half_sub_pos z hy) (half_sub_lt_one z hy)
  have hphi0_eq : ∀ u v hu0 hu1 hv0 hv1, u = v → phi0 u hu0 hu1 = phi0 v hv0 hv1 := by
    rintro u _ _ _ _ _ rfl; rfl
  have hΦ_inv : ∀ z, Φ (S1K.inv z) = -Φ z := by
    intro z
    dsimp only [Φ, S1K.inv]
    by_cases hy : (z.y : ℝ) = 0
    · simp [hy]
    · have hny : ((-z.y : AlgReal) : ℝ) ≠ 0 := by simp [hy]
      rw [dif_neg hny, dif_neg hy]
      by_cases hpos : 0 < (z.y : ℝ)
      · have hnpos : ¬ (0 < ((-z.y : AlgReal) : ℝ)) := by simp; linarith
        rw [if_neg hnpos, if_pos hpos]
      · have hnpos : 0 < ((-z.y : AlgReal) : ℝ) := by
          simp only [IntermediateField.coe_neg]; push_neg at hpos
          exact neg_pos.mpr (lt_of_le_of_ne hpos hy)
        rw [if_pos hnpos, if_neg hpos, neg_neg]
  have hΦ_neg : ∀ z, Φ (S1K.negZ z) = Φ z := by
    intro z
    dsimp only [Φ, S1K.negZ]
    by_cases hy : (z.y : ℝ) = 0
    · simp [hy]
    · have hny : ((-z.y : AlgReal) : ℝ) ≠ 0 := by simp [hy]
      rw [dif_neg hny, dif_neg hy]
      have h1 : (1 - -z.x) / 2 = 1 - (1 - z.x) / 2 := by ring
      have hc := hcomp ((1 - z.x) / 2) (half_sub_pos z hy) (half_sub_lt_one z hy)
      have heq : phi0 ((1 - -z.x) / 2) (half_sub_pos (S1K.negZ z) hny) (half_sub_lt_one (S1K.negZ z) hny) =
          -phi0 ((1 - z.x) / 2) (half_sub_pos z hy) (half_sub_lt_one z hy) := by
        rw [← hc]; exact hphi0_eq _ _ _ _ _ _ h1
      by_cases hpos : 0 < (z.y : ℝ)
      · have hnpos : ¬ (0 < ((-z.y : AlgReal) : ℝ)) := by simp; linarith
        rw [if_neg hnpos, if_pos hpos, heq, neg_neg]
      · have hnpos : 0 < ((-z.y : AlgReal) : ℝ) := by
          simp only [IntermediateField.coe_neg]; push_neg at hpos
          exact neg_pos.mpr (lt_of_le_of_ne hpos hy)
        rw [if_pos hnpos, if_neg hpos, heq]
  have hmul_pos_pos_pos : ∀ z1 z2 : S1K,
      0 < (z1.y : ℝ) → 0 < (z2.y : ℝ) → 0 < ((S1K.mul z1 z2).y : ℝ) →
      Φ (S1K.mul z1 z2) = Φ z1 + Φ z2 := by
    intro z1 z2 hy1 hy2 hy3
    obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := s1k_pos_triple z1 z2 hy1 hy2 hy3
    have htri_abc := htri a b c ha hb hc
    have hΦ1 : Φ z1 = phi0 ((1 - z1.x) / 2) (half_sub_pos z1 (ne_of_gt hy1))
        (half_sub_lt_one z1 (ne_of_gt hy1)) := by
      dsimp only [Φ]; rw [dif_neg (ne_of_gt hy1), if_pos hy1]
    have hΦ2 : Φ z2 = phi0 ((1 - z2.x) / 2) (half_sub_pos z2 (ne_of_gt hy2))
        (half_sub_lt_one z2 (ne_of_gt hy2)) := by
      dsimp only [Φ]; rw [dif_neg (ne_of_gt hy2), if_pos hy2]
    have hΦ3 : Φ (S1K.mul z1 z2) = phi0 ((1 - (S1K.mul z1 z2).x) / 2)
        (half_sub_pos _ (ne_of_gt hy3)) (half_sub_lt_one _ (ne_of_gt hy3)) := by
      dsimp only [Φ]; rw [dif_neg (ne_of_gt hy3), if_pos hy3]
    have h1' : phi0 (b * c / ((a + b) * (a + c)))
        (by simp; positivity) (by simp; rw [div_lt_one (by positivity)]; nlinarith) = Φ z1 := by
      rw [hΦ1]; exact hphi0_eq _ _ _ _ _ _ h1
    have h2' : phi0 (c * a / ((b + c) * (b + a)))
        (by simp; positivity) (by simp; rw [div_lt_one (by positivity)]; nlinarith) = Φ z2 := by
      rw [hΦ2]; exact hphi0_eq _ _ _ _ _ _ h2
    have h3' : phi0 (a * b / ((c + a) * (c + b)))
        (by simp; positivity) (by simp; rw [div_lt_one (by positivity)]; nlinarith) = -Φ (S1K.mul z1 z2) := by
      rw [hΦ3, ← hcomp ((1 - (S1K.mul z1 z2).x) / 2)
        (half_sub_pos _ (ne_of_gt hy3)) (half_sub_lt_one _ (ne_of_gt hy3))]
      exact hphi0_eq _ _ _ _ _ _ h3
    rw [h1', h2', h3'] at htri_abc
    calc Φ (S1K.mul z1 z2)
        = Φ z1 + Φ z2 - (Φ z1 + Φ z2 + -Φ (S1K.mul z1 z2)) := by abel
      _ = Φ z1 + Φ z2 := by rw [htri_abc, sub_zero]
  have hmul_pos_pos : ∀ z1 z2 : S1K, 0 < (z1.y : ℝ) → 0 < (z2.y : ℝ) →
      Φ (S1K.mul z1 z2) = Φ z1 + Φ z2 := by
    intro z1 z2 hy1 hy2
    rcases lt_trichotomy ((S1K.mul z1 z2).y : ℝ) 0 with hy3 | hy3 | hy3
    · let w1 := S1K.negZ (S1K.inv z1)
      let w2 := S1K.negZ (S1K.inv z2)
      have hw1 : 0 < (w1.y : ℝ) := by simpa [w1, S1K.negZ, S1K.inv] using hy1
      have hw2 : 0 < (w2.y : ℝ) := by simpa [w2, S1K.negZ, S1K.inv] using hy2
      have hmul_w : S1K.mul w1 w2 = S1K.inv (S1K.mul z1 z2) := by
        apply S1K.ext <;> dsimp [w1, w2, S1K.mul, S1K.negZ, S1K.inv] <;> ring
      have hw3 : 0 < ((S1K.mul w1 w2).y : ℝ) := by
        rw [hmul_w]; simp only [S1K.inv, IntermediateField.coe_neg]; linarith
      have h := hmul_pos_pos_pos w1 w2 hw1 hw2 hw3
      rw [hmul_w, hΦ_inv] at h
      have h1 : Φ w1 = -Φ z1 := by dsimp only [w1]; rw [hΦ_neg, hΦ_inv]
      have h2 : Φ w2 = -Φ z2 := by dsimp only [w2]; rw [hΦ_neg, hΦ_inv]
      rw [h1, h2] at h
      calc Φ (S1K.mul z1 z2) = -(-Φ (S1K.mul z1 z2)) := by abel
        _ = -(-Φ z1 + -Φ z2) := by rw [h]
        _ = Φ z1 + Φ z2 := by abel
    · have hz3 : Φ (S1K.mul z1 z2) = 0 := by dsimp only [Φ]; rw [dif_pos hy3]
      have hx3 : ((S1K.mul z1 z2).x : ℝ) = 1 ∨ ((S1K.mul z1 z2).x : ℝ) = -1 := by
        have hsq := congrArg Subtype.val (S1K.mul z1 z2).hsq
        simp only [IntermediateField.coe_add, IntermediateField.coe_pow,
          IntermediateField.coe_one, hy3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero] at hsq
        exact sq_eq_one_iff.mp hsq
      have hmul_inv : ∀ w : S1K, S1K.mul z1 w = S1K.mul z1 z2 → w = z2 := by
        intro w hw
        have h1 : S1K.mul (S1K.inv z1) (S1K.mul z1 w) = S1K.mul (S1K.inv z1) (S1K.mul z1 z2) :=
          congrArg (S1K.mul (S1K.inv z1)) hw
        have hleft : ∀ u : S1K, S1K.mul (S1K.inv z1) (S1K.mul z1 u) = u := by
          intro u
          apply S1K.ext <;> dsimp [S1K.mul, S1K.inv]
          · linear_combination u.x * z1.hsq
          · linear_combination u.y * z1.hsq
        rw [hleft, hleft] at h1; exact h1
      rcases hx3 with hx1 | hxm1
      · have hz2 : z2 = S1K.inv z1 := by
          symm; apply hmul_inv
          apply S1K.ext
          · apply algReal_ext; rw [hx1]; dsimp [S1K.mul, S1K.inv]
            have := congrArg Subtype.val z1.hsq; simpa [sq] using this
          · apply algReal_ext; rw [hy3]; dsimp [S1K.mul, S1K.inv]; simp; ring
        rw [hz3, hz2, hΦ_inv, add_neg_cancel]
      · have hz2 : z2 = S1K.negZ (S1K.inv z1) := by
          symm; apply hmul_inv
          apply S1K.ext
          · change z1.x * (-z1.x) - z1.y * (-(-z1.y)) = (S1K.mul z1 z2).x
            rw [algReal_ext (show ((S1K.mul z1 z2).x : ℝ) = ((-1 : AlgReal) : ℝ) by
              rw [coe_neg_alg, coe_one_alg]; exact hxm1)]
            linear_combination -z1.hsq
          · apply algReal_ext; rw [hy3]; dsimp [S1K.mul, S1K.negZ, S1K.inv]; simp; ring
        rw [hz3, hz2, hΦ_neg, hΦ_inv, add_neg_cancel]
    · exact hmul_pos_pos_pos z1 z2 hy1 hy2 hy3
  refine ⟨Φ, ?_, ?_⟩
  · intro z1 z2
    have hmul_zero_left : ∀ z : S1K, (z.y : ℝ) = 0 → ∀ w : S1K, Φ (S1K.mul z w) = Φ z + Φ w := by
      intro z hy w
      have hΦz : Φ z = 0 := by dsimp only [Φ]; rw [dif_pos hy]
      have hx : (z.x : ℝ) = 1 ∨ (z.x : ℝ) = -1 := by
        have hsq := congrArg Subtype.val z.hsq
        simp only [IntermediateField.coe_add, IntermediateField.coe_pow,
          IntermediateField.coe_one, hy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero] at hsq
        exact sq_eq_one_iff.mp hsq
      have hy0 : z.y = 0 := algReal_ext hy
      rcases hx with hx1 | hxm1
      · have hx1' : z.x = 1 := algReal_ext hx1
        have hzw : S1K.mul z w = w := by apply S1K.ext <;> simp [S1K.mul, hx1', hy0]
        rw [hzw, hΦz, zero_add]
      · have hxm1' : z.x = -1 := algReal_ext hxm1
        have hzw : S1K.mul z w = S1K.negZ w := by apply S1K.ext <;> simp [S1K.mul, S1K.negZ, hxm1', hy0]
        rw [hzw, hΦ_neg, hΦz, zero_add]
    have hmul_comm : ∀ a b, S1K.mul a b = S1K.mul b a := by
      intro a b; apply S1K.ext <;> dsimp [S1K.mul] <;> ring
    rcases lt_trichotomy (z1.y : ℝ) 0 with hy1 | hy1 | hy1
    · rcases lt_trichotomy (z2.y : ℝ) 0 with hy2 | hy2 | hy2
      · have h1 := hmul_pos_pos (S1K.inv z1) (S1K.inv z2) (by simp [S1K.inv]; linarith) (by simp [S1K.inv]; linarith)
        have hinv_mul : S1K.mul (S1K.inv z1) (S1K.inv z2) = S1K.inv (S1K.mul z1 z2) := by
          apply S1K.ext <;> dsimp [S1K.mul, S1K.inv] <;> ring
        rw [hinv_mul, hΦ_inv, hΦ_inv, hΦ_inv] at h1
        calc Φ (S1K.mul z1 z2) = -(-Φ (S1K.mul z1 z2)) := by abel
          _ = -(-Φ z1 + -Φ z2) := by rw [h1]
          _ = Φ z1 + Φ z2 := by abel
      · rw [hmul_comm, hmul_zero_left z2 hy2 z1, add_comm]
      · have h1 := hmul_pos_pos (S1K.negZ z1) z2 (by simp [S1K.negZ]; linarith) hy2
        have hneg_mul : S1K.mul (S1K.negZ z1) z2 = S1K.negZ (S1K.mul z1 z2) := by
          apply S1K.ext <;> dsimp [S1K.mul, S1K.negZ] <;> ring
        rw [hneg_mul, hΦ_neg, hΦ_neg] at h1
        exact h1
    · exact hmul_zero_left z1 hy1 z2
    · rcases lt_trichotomy (z2.y : ℝ) 0 with hy2 | hy2 | hy2
      · have h1 := hmul_pos_pos z1 (S1K.negZ z2) hy1 (by simp [S1K.negZ]; linarith)
        have hneg_mul : S1K.mul z1 (S1K.negZ z2) = S1K.negZ (S1K.mul z1 z2) := by
          apply S1K.ext <;> dsimp [S1K.mul, S1K.negZ] <;> ring
        rw [hneg_mul, hΦ_neg, hΦ_neg] at h1
        exact h1
      · rw [hmul_comm, hmul_zero_left z2 hy2 z1, add_comm]
      · exact hmul_pos_pos z1 z2 hy1 hy2
  · intro u hu0 hu1
    have hypos : 0 < ((2 * algSqrt (u * (1 - u)) (by rw [coe_mul_alg, coe_sub_alg, coe_one_alg]; nlinarith) : AlgReal) : ℝ) := by
      simp only [coe_mul_alg, coe_two_alg, algSqrt_coe]
      have hpos : 0 < (u : ℝ) * (1 - (u : ℝ)) := by nlinarith
      positivity
    dsimp only [Φ]
    rw [dif_neg (ne_of_gt hypos), if_pos hypos]
    exact hphi0_eq _ _ _ _ _ _ (by ring)

/-! ### Section 6: Explicit Dehn invariant of orthTet x y z -/

private lemma dehn_tmul_pi_div_two (r : ℝ) :
    TensorProduct.tmul ℤ r (QuotientAddGroup.mk (Real.pi / 2) : AngleModPi) = 0 := by
  have h2 : (2 : ℤ) • (QuotientAddGroup.mk (Real.pi / 2) : AngleModPi) = 0 := by
    rw [← QuotientAddGroup.mk_zsmul]
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨1, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_one, one_mul, Int.cast_ofNat]
    ring
  calc TensorProduct.tmul ℤ r (QuotientAddGroup.mk (Real.pi / 2) : AngleModPi)
      = TensorProduct.tmul ℤ ((2 : ℤ) • (r / 2)) (QuotientAddGroup.mk (Real.pi / 2) : AngleModPi) := by
        congr 1; simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    _ = TensorProduct.tmul ℤ (r / 2) ((2 : ℤ) • (QuotientAddGroup.mk (Real.pi / 2) : AngleModPi)) := by
        rw [TensorProduct.smul_tmul]
    _ = 0 := by rw [h2, TensorProduct.tmul_zero]

private lemma dehn_tmul_pi_div_two_sub (r θ : ℝ) :
    TensorProduct.tmul ℤ r (QuotientAddGroup.mk (Real.pi / 2 - θ) : AngleModPi) =
      -TensorProduct.tmul ℤ r (QuotientAddGroup.mk θ : AngleModPi) := by
  have hsub : (QuotientAddGroup.mk (Real.pi / 2 - θ) : AngleModPi) =
      QuotientAddGroup.mk (Real.pi / 2) - QuotientAddGroup.mk θ := by
    rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, sub_eq_add_neg]
  rw [hsub, TensorProduct.tmul_sub, dehn_tmul_pi_div_two, zero_sub]

private lemma arccos_div_sqrt_eq_arcsin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.arccos (a / Real.sqrt (a ^ 2 + b ^ 2)) =
      Real.arcsin (Real.sqrt (b ^ 2 / (a ^ 2 + b ^ 2))) := by
  have hden : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt (b ^ 2 / (a ^ 2 + b ^ 2)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le]
  rw [h1]
  have hle1 : b / Real.sqrt (a ^ 2 + b ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hge0 : 0 ≤ b / Real.sqrt (a ^ 2 + b ^ 2) := by positivity
  have hcos : Real.cos (Real.arcsin (b / Real.sqrt (a ^ 2 + b ^ 2))) =
      a / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.cos_arcsin]
    have hsq : 1 - (b / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 / (a ^ 2 + b ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have hne : a ^ 2 + b ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hsq, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  have hmem : Real.arcsin (b / Real.sqrt (a ^ 2 + b ^ 2)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · exact Real.arcsin_nonneg.mpr hge0
    · linarith [Real.arcsin_le_pi_div_two (b / Real.sqrt (a ^ 2 + b ^ 2)), Real.pi_pos]
  rw [← hcos, Real.arccos_cos hmem.1 hmem.2]

private lemma vec0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma tetDehn_orthTet {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    tetDehn (orthTet x y z) =
      TensorProduct.tmul ℤ x (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (z ^ 2 / (y ^ 2 + z ^ 2))))) +
      TensorProduct.tmul ℤ z (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (x ^ 2 / (y ^ 2 + x ^ 2))))) -
      TensorProduct.tmul ℤ (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))
        (QuotientAddGroup.mk (Real.arcsin (Real.sqrt ((z ^ 2 / (y ^ 2 + z ^ 2)) * (x ^ 2 / (y ^ 2 + x ^ 2)))))) := by
  have hsum : tetDehn (orthTet x y z) =
      TensorProduct.tmul ℤ (norm3 (sub3 (orthTet x y z 1) (orthTet x y z 0)))
        (QuotientAddGroup.mk (dihedralAngle (orthTet x y z) 0 1)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (orthTet x y z 2) (orthTet x y z 0)))
        (QuotientAddGroup.mk (dihedralAngle (orthTet x y z) 0 2)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (orthTet x y z 3) (orthTet x y z 0)))
        (QuotientAddGroup.mk (dihedralAngle (orthTet x y z) 0 3)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (orthTet x y z 2) (orthTet x y z 1)))
        (QuotientAddGroup.mk (dihedralAngle (orthTet x y z) 1 2)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (orthTet x y z 3) (orthTet x y z 1)))
        (QuotientAddGroup.mk (dihedralAngle (orthTet x y z) 1 3)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (orthTet x y z 3) (orthTet x y z 2)))
        (QuotientAddGroup.mk (dihedralAngle (orthTet x y z) 2 3)) := by
    unfold tetDehn
    simp only [Fin.sum_univ_four]
    norm_num
    abel
  have hxyz : 0 < x * y * z := by positivity
  have h01_len : norm3 (sub3 (orthTet x y z 1) (orthTet x y z 0)) = x := by
    unfold norm3 dot3 sub3 orthTet
    simp only [Fin.sum_univ_three, vec0, vec1, vec2]
    have : (x - 0) * (x - 0) + (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) = x ^ 2 := by ring
    rw [this, Real.sqrt_sq hx.le]
  have h23_len : norm3 (sub3 (orthTet x y z 3) (orthTet x y z 2)) = z := by
    unfold norm3 dot3 sub3 orthTet
    simp only [Fin.sum_univ_three, vec0, vec1, vec2]
    have : (x - x) * (x - x) + (y - y) * (y - y) + (z - 0) * (z - 0) = z ^ 2 := by ring
    rw [this, Real.sqrt_sq hz.le]
  have h03_len : norm3 (sub3 (orthTet x y z 3) (orthTet x y z 0)) = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
    unfold norm3 dot3 sub3 orthTet
    simp only [Fin.sum_univ_three, vec0, vec1, vec2]
    congr 1; ring
  have h02 : dihedralAngle (orthTet x y z) 0 2 = Real.pi / 2 := by
    unfold dihedralAngle otherVertices inwardNormal cross3 sub3 dot3 orthTet
    simp only [Fin.val_zero, Fin.val_two, Fin.sum_univ_three, vec0, vec1, vec2]
    rw [if_pos (by nlinarith), if_neg (by nlinarith)]
    rw [show -(-((y - 0) * (0 - 0) - (0 - 0) * (0 - 0)) * ((y - 0) * (z - 0) - (0 - 0) * (y - 0)) +
        -((0 - 0) * (x - 0) - (x - 0) * (0 - 0)) * ((0 - 0) * (x - 0) - (x - 0) * (z - 0)) +
        -((x - 0) * (0 - 0) - (y - 0) * (x - 0)) * ((x - 0) * (y - 0) - (y - 0) * (x - 0))) = 0 by ring,
      zero_div, Real.arccos_zero]
  have h12 : dihedralAngle (orthTet x y z) 1 2 = Real.pi / 2 := by
    unfold dihedralAngle otherVertices inwardNormal cross3 sub3 dot3 orthTet
    simp only [Fin.val_one, Fin.val_two, Fin.sum_univ_three, vec0, vec1, vec2]
    rw [if_neg (by nlinarith), if_pos (by nlinarith)]
    rw [show -(((y - 0) * (0 - 0) - (0 - 0) * (0 - 0)) * -((y - 0) * (z - 0) - (0 - 0) * (y - 0)) +
        ((0 - 0) * (0 - x) - (x - x) * (0 - 0)) * -((0 - 0) * (x - x) - (x - x) * (z - 0)) +
        ((x - x) * (0 - 0) - (y - 0) * (0 - x)) * -((x - x) * (y - 0) - (y - 0) * (x - x))) = 0 by ring,
      zero_div, Real.arccos_zero]
  have h13 : dihedralAngle (orthTet x y z) 1 3 = Real.pi / 2 := by
    have hv3 : (3 : Fin 4).val = 3 := rfl
    unfold dihedralAngle otherVertices inwardNormal cross3 sub3 dot3 orthTet
    simp only [Fin.val_one, hv3, Fin.sum_univ_three, vec0, vec1, vec2]
    rw [if_pos (by nlinarith), if_neg (by nlinarith)]
    rw [show -(-((y - 0) * (0 - 0) - (z - 0) * (0 - 0)) * ((y - 0) * (0 - 0) - (z - 0) * (y - 0)) +
        -((z - 0) * (0 - x) - (x - x) * (0 - 0)) * ((z - 0) * (x - x) - (x - x) * (0 - 0)) +
        -((x - x) * (0 - 0) - (y - 0) * (0 - x)) * ((x - x) * (y - 0) - (y - 0) * (x - x))) = 0 by ring,
      zero_div, Real.arccos_zero]
  have h01 : dihedralAngle (orthTet x y z) 0 1 =
      Real.arcsin (Real.sqrt (z ^ 2 / (y ^ 2 + z ^ 2))) := by
    rw [← arccos_div_sqrt_eq_arcsin hy hz]
    unfold dihedralAngle otherVertices inwardNormal norm3 sub3 dot3 orthTet
    simp only [Fin.val_zero, Fin.val_one, Fin.sum_univ_three, vec0, vec1, vec2, cross3]
    rw [if_neg (by nlinarith), if_pos (by nlinarith)]
    congr 1
    have hstep : ∀ {a b c : ℝ}, a = (x * y) ^ 2 → b = (x * y) ^ 2 → c = x ^ 2 * (y ^ 2 + z ^ 2) →
        a / (Real.sqrt b * Real.sqrt c) = y / Real.sqrt (y ^ 2 + z ^ 2) := by
      rintro _ _ _ rfl rfl rfl
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
      have hxy : x * y ≠ 0 := by positivity
      have hx' : x ≠ 0 := ne_of_gt hx
      have hsq : Real.sqrt (y ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hxy, hx', hsq]
    apply hstep <;> (simp only [cross3, vec0, vec1, vec2]; ring)
  have h23 : dihedralAngle (orthTet x y z) 2 3 =
      Real.arcsin (Real.sqrt (x ^ 2 / (y ^ 2 + x ^ 2))) := by
    rw [← arccos_div_sqrt_eq_arcsin hy hx]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    unfold dihedralAngle otherVertices inwardNormal norm3 sub3 dot3 orthTet
    simp only [Fin.val_two, hv3, Fin.sum_univ_three, vec0, vec1, vec2, cross3]
    rw [if_neg (by nlinarith), if_pos (by nlinarith)]
    congr 1
    have hstep : ∀ {a b c : ℝ}, a = (y * z) ^ 2 → b = z ^ 2 * (y ^ 2 + x ^ 2) → c = (y * z) ^ 2 →
        a / (Real.sqrt b * Real.sqrt c) = y / Real.sqrt (y ^ 2 + x ^ 2) := by
      rintro _ _ _ rfl rfl rfl
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
      have hyz : y * z ≠ 0 := by positivity
      have hz' : z ≠ 0 := ne_of_gt hz
      have hsq : Real.sqrt (y ^ 2 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hyz, hz', hsq]
    apply hstep <;> (simp only [cross3, vec0, vec1, vec2]; ring)
  have h03 : dihedralAngle (orthTet x y z) 0 3 =
      Real.pi / 2 - Real.arcsin (Real.sqrt ((z ^ 2 / (y ^ 2 + z ^ 2)) * (x ^ 2 / (y ^ 2 + x ^ 2)))) := by
    have harg : Real.arccos (Real.sqrt ((z ^ 2 / (y ^ 2 + z ^ 2)) * (x ^ 2 / (y ^ 2 + x ^ 2)))) =
        Real.pi / 2 - Real.arcsin (Real.sqrt ((z ^ 2 / (y ^ 2 + z ^ 2)) * (x ^ 2 / (y ^ 2 + x ^ 2)))) :=
      rfl
    rw [← harg]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    unfold dihedralAngle otherVertices inwardNormal norm3 sub3 dot3 orthTet
    simp only [Fin.val_zero, hv3, Fin.sum_univ_three, vec0, vec1, vec2, cross3]
    rw [if_neg (by nlinarith), if_pos (by nlinarith)]
    congr 1
    have hstep : ∀ {a b c : ℝ}, a = (x * z) ^ 2 → b = x ^ 2 * (y ^ 2 + z ^ 2) → c = z ^ 2 * (y ^ 2 + x ^ 2) →
        a / (Real.sqrt b * Real.sqrt c) = Real.sqrt (z ^ 2 / (y ^ 2 + z ^ 2) * (x ^ 2 / (y ^ 2 + x ^ 2))) := by
      rintro _ _ _ rfl rfl rfl
      rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_mul (sq_nonneg z),
        Real.sqrt_sq hx.le, Real.sqrt_sq hz.le,
        Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg z),
        Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hz.le, Real.sqrt_sq hx.le]
      have hx' : x ≠ 0 := ne_of_gt hx
      have hz' : z ≠ 0 := ne_of_gt hz
      have hsq1 : Real.sqrt (y ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hsq2 : Real.sqrt (y ^ 2 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hx', hz', hsq1, hsq2]
    apply hstep <;> (simp only [cross3, vec0, vec1, vec2]; ring)
  rw [hsum, h01_len, h23_len, h03_len, h01, h02, h03, h12, h13, h23,
    dehn_tmul_pi_div_two, dehn_tmul_pi_div_two, dehn_tmul_pi_div_two,
    dehn_tmul_pi_div_two_sub]
  abel

/-! ### Section 7: Split into build_f1_of_sydler, build_phi0_of_sydler, and proof_H2 -/

private lemma build_f1_of_sydler {X : Type} [AddCommGroup X] [Module AlgReal X]
    (T : ∀ u v : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < (v : ℝ) → (v : ℝ) < 1 → X)
    (hSyd : IsSydlerMap X T) :
    ∃ (f1 : { u : AlgReal // 0 < (u : ℝ) ∧ (u : ℝ) < 1 } → X),
      (∀ u v : { u : AlgReal // 0 < (u : ℝ) ∧ (u : ℝ) < 1 },
        T u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2 =
          f1 u + f1 v - f1 ⟨u.1 * v.1, mul_pos_alg u.2.1 v.2.1, mul_lt_one_alg u.2.1 u.2.2 v.2.1 v.2.2⟩) ∧
      (∀ (u : AlgReal) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1),
        u • f1 ⟨u, hu0, hu1⟩ +
          (1 - u) • f1 ⟨1 - u, by rw [coe_sub_alg, coe_one_alg]; linarith,
            by rw [coe_sub_alg, coe_one_alg]; linarith⟩ = 0) := by
  rcases hSyd with ⟨hT_sym, hT_coc, hT_syd2, _⟩
  let U := { u : AlgReal // 0 < (u : ℝ) ∧ (u : ℝ) < 1 }
  let umul : U → U → U := fun u v =>
    ⟨u.1 * v.1, mul_pos_alg u.2.1 v.2.1, mul_lt_one_alg u.2.1 u.2.2 v.2.1 v.2.2⟩
  have hT_eq : ∀ u1 u2 v1 v2 hu10 hu11 hv10 hv11 hu20 hu21 hv20 hv21,
      u1 = u2 → v1 = v2 → T u1 v1 hu10 hu11 hv10 hv11 = T u2 v2 hu20 hu21 hv20 hv21 := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl; rfl
  obtain ⟨f, hf⟩ := jkt_thm1 umul
    (fun u v => Subtype.ext (mul_comm u.1 v.1))
    (fun u v w => Subtype.ext (mul_assoc u.1 v.1 w.1))
    (fun u v w h => Subtype.ext (mul_right_cancel₀ (fun h0 => by
      have := congrArg Subtype.val h0
      simp only [IntermediateField.coe_zero] at this; linarith [w.2.1]) (congrArg Subtype.val h)))
    ⟨(1 : AlgReal) / 2, by rw [coe_div_alg, coe_one_alg, coe_two_alg]; norm_num,
      by rw [coe_div_alg, coe_one_alg, coe_two_alg]; norm_num⟩
    (fun u v => T u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2)
    (fun u v => hT_sym u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2)
    (fun u v w => hT_coc u.1 v.1 w.1 u.2.1 u.2.2 v.2.1 v.2.2 w.2.1 w.2.2)
  let F : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) → X := fun a b ha hb =>
    a • f ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩ +
    b • f ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
  have hf_eq : ∀ u v : U, u.1 = v.1 → f u = f v := fun u v h => congrArg f (Subtype.ext h)
  have hF_sym : ∀ a b ha hb, F a b ha hb = F b a hb ha := by
    intro a b ha hb; dsimp only [F]; exact add_comm _ _
  have hF_hom : ∀ c a b hc ha hb,
      F (c * a) (c * b) (mul_pos_alg hc ha) (mul_pos_alg hc hb) = c • F a b ha hb := by
    intro c a b hc ha hb
    have hc_ne : c ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; simp only [IntermediateField.coe_zero] at this; linarith
    have hab_ne : a + b ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0
      simp only [IntermediateField.coe_add, IntermediateField.coe_zero] at this; linarith
    have hba_ne : b + a ≠ 0 := by rwa [add_comm]
    dsimp only [F]
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; exact hf_eq _ _ (by field_simp [hc_ne, hab_ne])
    · congr 1; exact hf_eq _ _ (by field_simp [hc_ne, hba_ne])
  have hF_coc : ∀ a b c ha hb hc,
      F a b ha hb + F (a + b) c (add_pos_alg ha hb) hc =
        F a (b + c) ha (add_pos_alg hb hc) + F b c hb hc := by
    intro a b c ha hb hc
    have hab : 0 < ((a + b : AlgReal) : ℝ) := add_pos_alg ha hb
    have hbc : 0 < ((b + c : AlgReal) : ℝ) := add_pos_alg hb hc
    have hab_ne : a + b ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; simp at this; linarith
    have hba_ne : b + a ≠ 0 := by rwa [add_comm]
    have hbc_ne : b + c ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; simp at this; linarith
    have hcb_ne : c + b ≠ 0 := by rwa [add_comm]
    have habc_ne : (a + b) + c ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; simp at this; linarith
    have h1 := hf ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩
      ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩
    have h2 := hf ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
      ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩
    have h3 := hf ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩
      ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩
    have h4 := hf ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
      ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩
    have hs2 := hT_syd2 a b c ha hb hc
    rw [h1, h2, h3, h4] at hs2
    have hprod1 : (a / (a + b)) * ((a + b) / ((a + b) + c)) = a / (a + (b + c)) := by
      rw [add_assoc]; field_simp [hab_ne]
    have hprod2 : (b / (b + a)) * ((a + b) / ((a + b) + c)) = b / ((b + c) + a) := by
      have hba : b + a = a + b := add_comm b a
      have hsum : (a + b) + c = (b + c) + a := by ring
      rw [hba, hsum]; field_simp [hab_ne]
    have hprod3 : (b / (b + c)) * ((b + c) / ((b + c) + a)) = b / ((b + c) + a) := by
      field_simp [hbc_ne]
    have hprod4 : (c / (c + b)) * ((b + c) / ((b + c) + a)) = c / (c + (a + b)) := by
      have hcb : c + b = b + c := add_comm c b
      have hsum : (b + c) + a = c + (a + b) := by ring
      rw [hcb, hsum]; field_simp [hbc_ne]
    have hp1 : f (umul ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩
        ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩) =
        f ⟨a / (a + (b + c)), frac_pos ha hbc, frac_lt_one ha hbc⟩ := hf_eq _ _ hprod1
    have hp2 : f (umul ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
        ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩) =
        f (umul ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩
          ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩) :=
      hf_eq _ _ (hprod2.trans hprod3.symm)
    have hp4 : f (umul ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
        ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩) =
        f ⟨c / (c + (a + b)), frac_pos hc hab, frac_lt_one hc hab⟩ := hf_eq _ _ hprod4
    rw [hp1, hp2, hp4] at hs2
    dsimp only [F]
    simp only [smul_sub, smul_add, add_smul] at hs2 ⊢
    have hrearr :
        (a • f ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩ +
         b • f ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ +
         (a • f ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩ +
          b • f ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩ +
          c • f ⟨c / (c + (a + b)), frac_pos hc hab, frac_lt_one hc hab⟩)) -
        (a • f ⟨a / (a + (b + c)), frac_pos ha hbc, frac_lt_one ha hbc⟩ +
         (b • f ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩ +
          c • f ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩) +
         (b • f ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩ +
          c • f ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩)) =
        (a • f ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩ +
         a • f ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩ -
         a • f ⟨a / (a + (b + c)), frac_pos ha hbc, frac_lt_one ha hbc⟩ +
        (b • f ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ +
         b • f ⟨(a + b) / ((a + b) + c), frac_pos hab hc, frac_lt_one hab hc⟩ -
         b • f (umul ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩
           ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩))) -
        (b • f ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩ +
         b • f ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩ -
         b • f (umul ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩
           ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩) +
        (c • f ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩ +
         c • f ⟨(b + c) / ((b + c) + a), frac_pos hbc ha, frac_lt_one hbc ha⟩ -
         c • f ⟨c / (c + (a + b)), frac_pos hc hab, frac_lt_one hc hab⟩)) := by abel
    rw [hs2, sub_self] at hrearr
    exact sub_eq_zero.mp hrearr
  obtain ⟨lam, hlam_mul, hlam_F⟩ := jkt_thm2 F hF_sym hF_coc hF_hom
  have hlam_one : lam 1 = 0 := by
    have h := hlam_mul 1 1
    simp only [mul_one, one_smul] at h
    calc lam 1 = (lam 1 + lam 1) - lam 1 := by abel
      _ = lam 1 - lam 1 := by rw [← h]
      _ = 0 := sub_self _
  let L : AlgReal → X := fun a => a⁻¹ • lam a
  have hL_mul : ∀ a b : AlgReal, a ≠ 0 → b ≠ 0 → L (a * b) = L a + L b := by
    intro a b ha hb
    dsimp only [L]
    rw [hlam_mul, smul_add, smul_smul, smul_smul, mul_inv]
    have h1 : a⁻¹ * b⁻¹ * a = b⁻¹ := by field_simp [ha, hb]
    have h2 : a⁻¹ * b⁻¹ * b = a⁻¹ := by field_simp [ha, hb]
    rw [h1, h2, add_comm]
  let f1 : U → X := fun u => f u - L u.1
  have hf1_eq : ∀ u v : U, u.1 = v.1 → f1 u = f1 v := fun u v h => congrArg f1 (Subtype.ext h)
  have hf1_T : ∀ u v : U, T u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2 = f1 u + f1 v - f1 (umul u v) := by
    intro u v
    have hu_ne : u.1 ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; rw [coe_zero_alg] at this; linarith [u.2.1]
    have hv_ne : v.1 ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; rw [coe_zero_alg] at this; linarith [v.2.1]
    dsimp only [f1, umul]
    rw [hL_mul u.1 v.1 hu_ne hv_ne, hf u v]
    abel
  have hf1_comp : ∀ (u : AlgReal) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1),
      u • f1 ⟨u, hu0, hu1⟩ +
        (1 - u) • f1 ⟨1 - u, by rw [coe_sub_alg, coe_one_alg]; linarith,
          by rw [coe_sub_alg, coe_one_alg]; linarith⟩ = 0 := by
    intro u hu0 hu1
    have hu_ne : u ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; rw [coe_zero_alg] at this; linarith
    have h1u_pos : 0 < ((1 - u : AlgReal) : ℝ) := by rw [coe_sub_alg, coe_one_alg]; linarith
    have h1u_lt : ((1 - u : AlgReal) : ℝ) < 1 := by rw [coe_sub_alg, coe_one_alg]; linarith
    have h1u_ne : 1 - u ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0; rw [coe_zero_alg] at this; linarith
    have hF1 := hlam_F u (1 - u) hu0 h1u_pos
    have hu1sum : u + (1 - u) = 1 := by ring
    rw [hu1sum, hlam_one, sub_zero] at hF1
    dsimp only [F] at hF1
    have hfa : f ⟨u / (u + (1 - u)), frac_pos hu0 h1u_pos, frac_lt_one hu0 h1u_pos⟩ =
        f ⟨u, hu0, hu1⟩ := hf_eq _ _ (by change u / (u + (1 - u)) = u; rw [hu1sum, div_one])
    have hfb : f ⟨(1 - u) / ((1 - u) + u), frac_pos h1u_pos hu0, frac_lt_one h1u_pos hu0⟩ =
        f ⟨1 - u, h1u_pos, h1u_lt⟩ := hf_eq _ _ (by
          change (1 - u) / ((1 - u) + u) = 1 - u; rw [add_comm, hu1sum, div_one])
    rw [hfa, hfb] at hF1
    dsimp only [f1, L]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hu_ne, mul_inv_cancel₀ h1u_ne,
      one_smul, one_smul]
    calc u • f ⟨u, hu0, hu1⟩ - lam u + ((1 - u) • f ⟨1 - u, h1u_pos, h1u_lt⟩ - lam (1 - u))
        = (u • f ⟨u, hu0, hu1⟩ + (1 - u) • f ⟨1 - u, h1u_pos, h1u_lt⟩) - (lam u + lam (1 - u)) := by abel
      _ = 0 := by rw [hF1, sub_self]
  exact ⟨f1, hf1_T, hf1_comp⟩

private lemma kuhn_scale (x y z : AlgReal) (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ))
    (h1 : 0 ≤ ((x * y * z * (x + y + z) : AlgReal) : ℝ))
    (h2 : 0 ≤ (((y * z / ((x + y) * (x + z))) / (1 - y * z / ((x + y) * (x + z))) : AlgReal) : ℝ)) :
    (algSqrt (x * y * z * (x + y + z)) h1)⁻¹ * (y * z) =
      algSqrt ((y * z / ((x + y) * (x + z))) / (1 - y * z / ((x + y) * (x + z)))) h2 := by
  apply algReal_ext
  simp only [coe_mul_alg, coe_inv_alg, coe_div_alg, coe_sub_alg, coe_add_alg, coe_one_alg, algSqrt_coe]
  have hden : 1 - (y : ℝ) * (z : ℝ) / (((x : ℝ) + (y : ℝ)) * ((x : ℝ) + (z : ℝ))) =
      (x : ℝ) * ((x : ℝ) + (y : ℝ) + (z : ℝ)) / (((x : ℝ) + (y : ℝ)) * ((x : ℝ) + (z : ℝ))) := by
    have hne : ((x : ℝ) + (y : ℝ)) * ((x : ℝ) + (z : ℝ)) ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [hden, div_div_div_cancel_right₀ (by positivity)]
  have hlhs_pos : 0 ≤ (Real.sqrt ((x : ℝ) * (y : ℝ) * (z : ℝ) * ((x : ℝ) + (y : ℝ) + (z : ℝ))))⁻¹ *
      ((y : ℝ) * (z : ℝ)) := by positivity
  have hrhs_pos : 0 ≤ Real.sqrt ((y : ℝ) * (z : ℝ) / ((x : ℝ) * ((x : ℝ) + (y : ℝ) + (z : ℝ)))) :=
    Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hlhs_pos, ← Real.sqrt_sq hrhs_pos]
  congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h1' : (x : ℝ) ≠ 0 := ne_of_gt hx
  have h2' : (y : ℝ) ≠ 0 := ne_of_gt hy
  have h3' : (z : ℝ) ≠ 0 := ne_of_gt hz
  have h4' : (x : ℝ) + (y : ℝ) + (z : ℝ) ≠ 0 := by positivity
  field_simp [h1', h2', h3', h4']

private lemma build_phi0_of_sydler {X : Type} [AddCommGroup X] [Module AlgReal X]
    (T : ∀ u v : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < (v : ℝ) → (v : ℝ) < 1 → X)
    (hSyd : IsSydlerMap X T) :
    ∃ (f1 : ∀ u : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → X),
      (∀ u v hu0 hu1 hv0 hv1,
        T u v hu0 hu1 hv0 hv1 =
          f1 u hu0 hu1 + f1 v hv0 hv1 -
          f1 (u * v) (mul_pos_alg hu0 hv0) (mul_lt_one_alg hu0 hu1 hv0 hv1)) ∧
      (∀ u hu0 hu1,
        algSqrt ((1 - u) / (1 - (1 - u)))
          (by simp only [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg (by linarith) (by linarith)) •
          f1 (1 - u) (by rw [coe_sub_alg, coe_one_alg]; linarith) (by rw [coe_sub_alg, coe_one_alg]; linarith) =
        -(algSqrt (u / (1 - u))
          (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg hu0.le (by linarith)) •
          f1 u hu0 hu1)) ∧
      (∀ a b c : AlgReal, ∀ ha : 0 < (a : ℝ), ∀ hb : 0 < (b : ℝ), ∀ hc : 0 < (c : ℝ),
        algSqrt ((b * c / ((a + b) * (a + c))) / (1 - b * c / ((a + b) * (a + c))))
          (by simp only [coe_div_alg, coe_sub_alg, coe_mul_alg, coe_add_alg, coe_one_alg]
              apply div_nonneg (by positivity); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) •
          f1 (b * c / ((a + b) * (a + c)))
            (by simp; positivity) (by simp; rw [div_lt_one (by positivity)]; nlinarith) +
        algSqrt ((c * a / ((b + c) * (b + a))) / (1 - c * a / ((b + c) * (b + a))))
          (by simp only [coe_div_alg, coe_sub_alg, coe_mul_alg, coe_add_alg, coe_one_alg]
              apply div_nonneg (by positivity); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) •
          f1 (c * a / ((b + c) * (b + a)))
            (by simp; positivity) (by simp; rw [div_lt_one (by positivity)]; nlinarith) +
        algSqrt ((a * b / ((c + a) * (c + b))) / (1 - a * b / ((c + a) * (c + b))))
          (by simp only [coe_div_alg, coe_sub_alg, coe_mul_alg, coe_add_alg, coe_one_alg]
              apply div_nonneg (by positivity); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) •
          f1 (a * b / ((c + a) * (c + b)))
            (by simp; positivity) (by simp; rw [div_lt_one (by positivity)]; nlinarith) = 0) := by
  let U := { u : AlgReal // 0 < (u : ℝ) ∧ (u : ℝ) < 1 }
  let umul : U → U → U := fun u v =>
    ⟨u.1 * v.1, mul_pos_alg u.2.1 v.2.1, mul_lt_one_alg u.2.1 u.2.2 v.2.1 v.2.2⟩
  obtain ⟨f1, hf1_T, hf1_comp⟩ := build_f1_of_sydler T hSyd
  have hT_kuhn := hSyd.2.2.2
  have hf1_eq : ∀ u v : U, u.1 = v.1 → f1 u = f1 v := fun u v h => congrArg f1 (Subtype.ext h)
  let phi0 : ∀ u : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → X := fun u hu0 hu1 =>
    algSqrt (u / (1 - u)) (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg hu0.le (by linarith)) •
      f1 ⟨u, hu0, hu1⟩
  have hphi0_comp : ∀ u hu0 hu1,
      phi0 (1 - u) (by rw [coe_sub_alg, coe_one_alg]; linarith)
        (by rw [coe_sub_alg, coe_one_alg]; linarith) = -phi0 u hu0 hu1 := by
    intro u hu0 hu1
    have h1u : 0 < ((1 - u : AlgReal) : ℝ) := by rw [coe_sub_alg, coe_one_alg]; linarith
    have hc := hf1_comp u hu0 hu1
    let s : AlgReal := (algSqrt (u * (1 - u)) (by rw [coe_mul_alg, coe_sub_alg, coe_one_alg]; nlinarith))⁻¹
    have hs_mul := congrArg (s • ·) hc
    rw [smul_add, smul_smul, smul_smul, smul_zero] at hs_mul
    have hs1 : s * u = algSqrt (u / (1 - u))
        (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg hu0.le (by linarith)) := by
      apply algReal_ext
      simp only [s, coe_mul_alg, coe_inv_alg, algSqrt_coe, coe_div_alg, coe_sub_alg, coe_one_alg]
      rw [Real.sqrt_mul hu0.le, Real.sqrt_div hu0.le]
      have hsu : Real.sqrt (u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu0)
      have hs1u : Real.sqrt (1 - (u : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      field_simp [hsu, hs1u]
      rw [Real.sq_sqrt hu0.le]
    have hs2 : s * (1 - u) = algSqrt ((1 - u) / (1 - (1 - u)))
        (by simp only [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg (by linarith) (by linarith)) := by
      apply algReal_ext
      simp only [s, coe_mul_alg, coe_inv_alg, algSqrt_coe, coe_div_alg, coe_sub_alg, coe_one_alg]
      have hsub : 1 - (1 - (u : ℝ)) = (u : ℝ) := by ring
      rw [hsub, Real.sqrt_mul hu0.le, Real.sqrt_div (by linarith)]
      have hsu : Real.sqrt (u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu0)
      have hs1u : Real.sqrt (1 - (u : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      field_simp [hsu, hs1u]
      rw [Real.sq_sqrt (by linarith)]
    rw [hs1, hs2] at hs_mul
    dsimp only [phi0]
    exact eq_neg_of_add_eq_zero_right hs_mul
  have hphi0_tri : ∀ a b c : AlgReal, ∀ ha : 0 < (a : ℝ), ∀ hb : 0 < (b : ℝ), ∀ hc : 0 < (c : ℝ),
      phi0 (b * c / ((a + b) * (a + c)))
        (by simp; positivity)
        (by simp; rw [div_lt_one (by positivity)]; nlinarith) +
      phi0 (c * a / ((b + c) * (b + a)))
        (by simp; positivity)
        (by simp; rw [div_lt_one (by positivity)]; nlinarith) +
      phi0 (a * b / ((c + a) * (c + b)))
        (by simp; positivity)
        (by simp; rw [div_lt_one (by positivity)]; nlinarith) = 0 := by
    intro a b c ha hb hc
    have hk := hT_kuhn a b c ha hb hc
    rw [hf1_T ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
          ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩,
        hf1_T ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
          ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩,
        hf1_T ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩
          ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩] at hk
    have hpair : ∀ x y : AlgReal, ∀ hx : 0 < (x : ℝ), ∀ hy : 0 < (y : ℝ),
        x • f1 ⟨x / (x + y), frac_pos hx hy, frac_lt_one hx hy⟩ +
        y • f1 ⟨y / (y + x), frac_pos hy hx, frac_lt_one hy hx⟩ = 0 := by
      intro x y hx hy
      have hxy : 0 < ((x + y : AlgReal) : ℝ) := add_pos_alg hx hy
      have hxy_ne : x + y ≠ 0 := fun h0 => by
        have := congrArg Subtype.val h0; rw [coe_zero_alg] at this; linarith
      have h1 := congrArg ((x + y) • ·) (hf1_comp (x / (x + y)) (frac_pos hx hy) (frac_lt_one hx hy))
      rw [smul_add, smul_smul, smul_smul, smul_zero] at h1
      have hm1 : (x + y) * (x / (x + y)) = x := by field_simp [hxy_ne]
      have hm2 : (x + y) * (1 - x / (x + y)) = y := by field_simp [hxy_ne]; ring
      have heq2 : 1 - x / (x + y) = y / (y + x) := by
        have hyx_ne : y + x ≠ 0 := by rwa [add_comm]
        field_simp [hxy_ne, hyx_ne]; ring
      have hf1_sub : f1 ⟨1 - x / (x + y),
          by rw [coe_sub_alg, coe_one_alg]; linarith [frac_lt_one hx hy],
          by rw [coe_sub_alg, coe_one_alg]; linarith [frac_pos hx hy]⟩ =
          f1 ⟨y / (y + x), frac_pos hy hx, frac_lt_one hy hx⟩ := hf1_eq _ _ heq2
      rw [hm1, hm2, hf1_sub] at h1
      exact h1
    have hp_ab := congrArg (c • ·) (hpair a b ha hb)
    have hp_bc := congrArg (a • ·) (hpair b c hb hc)
    have hp_ca := congrArg (b • ·) (hpair c a hc ha)
    rw [smul_add, smul_smul, smul_smul, smul_zero] at hp_ab hp_bc hp_ca
    simp only [smul_sub, smul_add] at hk
    have hcancel :
        (b * c) • f1 ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ +
        (b * c) • f1 ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩ +
        ((c * a) • f1 ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩ +
         (c * a) • f1 ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩) +
        ((a * b) • f1 ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩ +
         (a * b) • f1 ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩) = 0 := by
      have h1 : b * c = c * b := mul_comm b c
      have h2 : c * a = a * c := mul_comm c a
      have h3 : a * b = b * a := mul_comm a b
      rw [show (b * c) • f1 ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ =
            (c * b) • f1 ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ by rw [h1],
          show (c * a) • f1 ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩ =
            (a * c) • f1 ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩ by rw [h2],
          show (a * b) • f1 ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩ =
            (b * a) • f1 ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩ by rw [h3]]
      calc _ = ((c * a) • f1 ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩ +
                (c * b) • f1 ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩) +
               ((a * b) • f1 ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩ +
                (a * c) • f1 ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩) +
               ((b * c) • f1 ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩ +
                (b * a) • f1 ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩) := by abel
        _ = 0 + 0 + 0 := by rw [hp_ab, hp_bc, hp_ca]
        _ = 0 := by abel
    have hsum_neg :
        (b * c) • f1 (umul ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
            ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩) +
        (c * a) • f1 (umul ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
            ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩) +
        (a * b) • f1 (umul ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩
            ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩) = 0 := by
      have hdiff :
          ((b * c) • f1 ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ +
           (b * c) • f1 ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩ +
           ((c * a) • f1 ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩ +
            (c * a) • f1 ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩) +
           ((a * b) • f1 ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩ +
            (a * b) • f1 ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩)) -
          ((b * c) • f1 (umul ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
              ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩) +
           (c * a) • f1 (umul ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
              ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩) +
           (a * b) • f1 (umul ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩
              ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩)) = 0 := by
        calc _ = (b * c) • f1 ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩ +
                 (b * c) • f1 ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩ -
                 (b * c) • f1 (umul ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
                   ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩) +
                 ((c * a) • f1 ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩ +
                  (c * a) • f1 ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩ -
                  (c * a) • f1 (umul ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
                    ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩)) +
                 ((a * b) • f1 ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩ +
                  (a * b) • f1 ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩ -
                  (a * b) • f1 (umul ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩
                    ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩)) := by abel
          _ = 0 := hk
      rw [hcancel, zero_sub, neg_eq_zero] at hdiff
      exact hdiff
    let s : AlgReal := (algSqrt (a * b * c * (a + b + c)) (by simp only [coe_mul_alg, coe_add_alg]; positivity))⁻¹
    have hs := congrArg (s • ·) hsum_neg
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_zero] at hs
    have hs_a : s * (b * c) = algSqrt ((b * c / ((a + b) * (a + c))) /
        (1 - b * c / ((a + b) * (a + c))))
        (by simp only [coe_div_alg, coe_sub_alg, coe_mul_alg, coe_add_alg, coe_one_alg]
            apply div_nonneg (by positivity); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) :=
      kuhn_scale a b c ha hb hc _ _
    have hs_b : s * (c * a) = algSqrt ((c * a / ((b + c) * (b + a))) /
        (1 - c * a / ((b + c) * (b + a))))
        (by simp only [coe_div_alg, coe_sub_alg, coe_mul_alg, coe_add_alg, coe_one_alg]
            apply div_nonneg (by positivity); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) := by
      have hseq : s = (algSqrt (b * c * a * (b + c + a)) (by simp only [coe_mul_alg, coe_add_alg]; positivity))⁻¹ := by
        dsimp only [s]; congr 1; apply algReal_ext; simp only [algSqrt_coe]; congr 1
        simp only [coe_mul_alg, coe_add_alg]; ring
      rw [hseq]; exact kuhn_scale b c a hb hc ha _ _
    have hs_c : s * (a * b) = algSqrt ((a * b / ((c + a) * (c + b))) /
        (1 - a * b / ((c + a) * (c + b))))
        (by simp only [coe_div_alg, coe_sub_alg, coe_mul_alg, coe_add_alg, coe_one_alg]
            apply div_nonneg (by positivity); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) := by
      have hseq : s = (algSqrt (c * a * b * (c + a + b)) (by simp only [coe_mul_alg, coe_add_alg]; positivity))⁻¹ := by
        dsimp only [s]; congr 1; apply algReal_ext; simp only [algSqrt_coe]; congr 1
        simp only [coe_mul_alg, coe_add_alg]; ring
      rw [hseq]; exact kuhn_scale c a b hc ha hb _ _
    have hu1 : f1 (umul ⟨b / (b + a), frac_pos hb ha, frac_lt_one hb ha⟩
        ⟨c / (c + a), frac_pos hc ha, frac_lt_one hc ha⟩) =
        f1 ⟨b * c / ((a + b) * (a + c)), by simp; positivity,
            by simp; rw [div_lt_one (by positivity)]; nlinarith⟩ := hf1_eq _ _ (by
        change (b / (b + a)) * (c / (c + a)) = b * c / ((a + b) * (a + c))
        rw [div_mul_div_comm, add_comm b a, add_comm c a])
    have hu2 : f1 (umul ⟨c / (c + b), frac_pos hc hb, frac_lt_one hc hb⟩
        ⟨a / (a + b), frac_pos ha hb, frac_lt_one ha hb⟩) =
        f1 ⟨c * a / ((b + c) * (b + a)), by simp; positivity,
            by simp; rw [div_lt_one (by positivity)]; nlinarith⟩ := hf1_eq _ _ (by
        change (c / (c + b)) * (a / (a + b)) = c * a / ((b + c) * (b + a))
        rw [div_mul_div_comm, add_comm c b, add_comm a b])
    have hu3 : f1 (umul ⟨a / (a + c), frac_pos ha hc, frac_lt_one ha hc⟩
        ⟨b / (b + c), frac_pos hb hc, frac_lt_one hb hc⟩) =
        f1 ⟨a * b / ((c + a) * (c + b)), by simp; positivity,
            by simp; rw [div_lt_one (by positivity)]; nlinarith⟩ := hf1_eq _ _ (by
        change (a / (a + c)) * (b / (b + c)) = a * b / ((c + a) * (c + b))
        rw [div_mul_div_comm, add_comm a c, add_comm b c])
    rw [hs_a, hs_b, hs_c] at hs
    rw [hu1, hu2, hu3] at hs
    exact hs
  exact ⟨fun u hu0 hu1 => f1 ⟨u, hu0, hu1⟩,
    fun u v hu0 hu1 hv0 hv1 => hf1_T ⟨u, hu0, hu1⟩ ⟨v, hv0, hv1⟩,
    hphi0_comp, hphi0_tri⟩

theorem proof_H2 :
    ∀ (X : Type) [AddCommGroup X] [Module AlgReal X]
      (T : ∀ u v : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < (v : ℝ) → (v : ℝ) < 1 → X),
      IsSydlerMap X T →
      ∃ Ψ : DehnSpace →+ X,
        ∀ (x y z : AlgReal) (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ)),
          Ψ (tetDehn (orthTet x y z)) =
            (x * z / y) • T (z ^ 2 / (y ^ 2 + z ^ 2)) (x ^ 2 / (y ^ 2 + x ^ 2))
              (orthParam_pos hy hz) (orthParam_lt_one hy hz)
              (orthParam_pos hy hx) (orthParam_lt_one hy hx) := by
  intro X _ _ T hSyd
  obtain ⟨f1, hf1_T, hphi0_comp, hphi0_tri⟩ := build_phi0_of_sydler T hSyd
  let phi0 : ∀ u : AlgReal, 0 < (u : ℝ) → (u : ℝ) < 1 → X := fun u hu0 hu1 =>
    algSqrt (u / (1 - u)) (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg hu0.le (by linarith)) •
      f1 u hu0 hu1
  obtain ⟨Φ, hΦ_mul, hΦ_arcsin⟩ := build_S1K_hom phi0 hphi0_comp hphi0_tri
  -- Subgroup H of AngleModPi with cos(2θ), sin(2θ) ∈ AlgReal
  have hcos_inv : ∀ θ₁ θ₂ : ℝ, -θ₁ + θ₂ ∈ AddSubgroup.zmultiples Real.pi →
      Real.cos (2 * θ₁) = Real.cos (2 * θ₂) ∧ Real.sin (2 * θ₁) = Real.sin (2 * θ₂) := by
    intro θ₁ θ₂ ⟨k, hk⟩
    have hdiff : 2 * θ₂ = 2 * θ₁ + (k : ℝ) * (2 * Real.pi) := by
      simp only [zsmul_eq_mul] at hk; linarith
    rw [hdiff, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  let cos2Q : AngleModPi → ℝ := fun q => Quotient.liftOn' q (fun θ => Real.cos (2 * θ)) (fun θ₁ θ₂ h =>
    (hcos_inv θ₁ θ₂ (QuotientAddGroup.leftRel_apply.mp h)).1)
  let sin2Q : AngleModPi → ℝ := fun q => Quotient.liftOn' q (fun θ => Real.sin (2 * θ)) (fun θ₁ θ₂ h =>
    (hcos_inv θ₁ θ₂ (QuotientAddGroup.leftRel_apply.mp h)).2)
  have hcos2Q_mk : ∀ θ : ℝ, cos2Q (QuotientAddGroup.mk θ) = Real.cos (2 * θ) := fun _ => rfl
  have hsin2Q_mk : ∀ θ : ℝ, sin2Q (QuotientAddGroup.mk θ) = Real.sin (2 * θ) := fun _ => rfl
  let H : AddSubgroup AngleModPi := {
    carrier := { q | cos2Q q ∈ AlgReal ∧ sin2Q q ∈ AlgReal }
    zero_mem' := by
      show cos2Q (QuotientAddGroup.mk 0) ∈ AlgReal ∧ sin2Q (QuotientAddGroup.mk 0) ∈ AlgReal
      rw [hcos2Q_mk, hsin2Q_mk]
      simp [AlgReal.one_mem, AlgReal.zero_mem]
    add_mem' := by
      intro q₁ q₂ h1 h2
      obtain ⟨θ₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨θ₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      change Real.cos (2 * θ₁) ∈ AlgReal ∧ Real.sin (2 * θ₁) ∈ AlgReal at h1
      change Real.cos (2 * θ₂) ∈ AlgReal ∧ Real.sin (2 * θ₂) ∈ AlgReal at h2
      show cos2Q (QuotientAddGroup.mk (θ₁ + θ₂)) ∈ AlgReal ∧
        sin2Q (QuotientAddGroup.mk (θ₁ + θ₂)) ∈ AlgReal
      rw [hcos2Q_mk, hsin2Q_mk]
      have harg : 2 * (θ₁ + θ₂) = 2 * θ₁ + 2 * θ₂ := by ring
      rw [harg, Real.cos_add, Real.sin_add]
      exact ⟨AlgReal.sub_mem (AlgReal.mul_mem h1.1 h2.1) (AlgReal.mul_mem h1.2 h2.2),
             AlgReal.add_mem (AlgReal.mul_mem h1.2 h2.1) (AlgReal.mul_mem h1.1 h2.2)⟩
    neg_mem' := by
      intro q h
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective q
      change Real.cos (2 * θ) ∈ AlgReal ∧ Real.sin (2 * θ) ∈ AlgReal at h
      show cos2Q (QuotientAddGroup.mk (-θ)) ∈ AlgReal ∧ sin2Q (QuotientAddGroup.mk (-θ)) ∈ AlgReal
      rw [hcos2Q_mk, hsin2Q_mk]
      have harg : 2 * (-θ) = -(2 * θ) := by ring
      rw [harg, Real.cos_neg, Real.sin_neg]
      exact ⟨h.1, AlgReal.neg_mem h.2⟩
  }
  let toS1K : H → S1K := fun q =>
    ⟨⟨cos2Q q.1, q.2.1⟩, ⟨sin2Q q.1, q.2.2⟩, by
      apply algReal_ext
      obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective q.1
      change (cos2Q q.1) ^ 2 + (sin2Q q.1) ^ 2 = 1
      rw [← hθ, hcos2Q_mk, hsin2Q_mk]
      exact Real.cos_sq_add_sin_sq _⟩
  let φ_H : H →+ X := {
    toFun := fun q => Φ (toS1K q)
    map_zero' := by
      have h0 : toS1K 0 = S1K.mul (toS1K 0) (toS1K 0) := by
        apply S1K.ext <;> apply algReal_ext
        · change cos2Q (QuotientAddGroup.mk 0) =
            cos2Q (QuotientAddGroup.mk 0) * cos2Q (QuotientAddGroup.mk 0) -
            sin2Q (QuotientAddGroup.mk 0) * sin2Q (QuotientAddGroup.mk 0)
          rw [hcos2Q_mk, hsin2Q_mk]; simp
        · change sin2Q (QuotientAddGroup.mk 0) =
            cos2Q (QuotientAddGroup.mk 0) * sin2Q (QuotientAddGroup.mk 0) +
            sin2Q (QuotientAddGroup.mk 0) * cos2Q (QuotientAddGroup.mk 0)
          rw [hcos2Q_mk, hsin2Q_mk]; simp
      have h := congrArg Φ h0
      rw [hΦ_mul] at h
      calc Φ (toS1K 0) = (Φ (toS1K 0) + Φ (toS1K 0)) - Φ (toS1K 0) := by abel
        _ = Φ (toS1K 0) - Φ (toS1K 0) := by rw [← h]
        _ = 0 := sub_self _
    map_add' := fun q1 q2 => by
      rw [← hΦ_mul]
      congr 1
      rcases q1 with ⟨q1, hq1⟩
      rcases q2 with ⟨q2, hq2⟩
      obtain ⟨θ1, rfl⟩ := QuotientAddGroup.mk_surjective q1
      obtain ⟨θ2, rfl⟩ := QuotientAddGroup.mk_surjective q2
      apply S1K.ext <;> apply algReal_ext
      · change cos2Q (QuotientAddGroup.mk (θ1 + θ2)) =
          cos2Q (QuotientAddGroup.mk θ1) * cos2Q (QuotientAddGroup.mk θ2) -
          sin2Q (QuotientAddGroup.mk θ1) * sin2Q (QuotientAddGroup.mk θ2)
        rw [hcos2Q_mk, hcos2Q_mk, hcos2Q_mk, hsin2Q_mk, hsin2Q_mk]
        have : 2 * (θ1 + θ2) = 2 * θ1 + 2 * θ2 := by ring
        rw [this, Real.cos_add]
      · change sin2Q (QuotientAddGroup.mk (θ1 + θ2)) =
          cos2Q (QuotientAddGroup.mk θ1) * sin2Q (QuotientAddGroup.mk θ2) +
          sin2Q (QuotientAddGroup.mk θ1) * cos2Q (QuotientAddGroup.mk θ2)
        rw [hsin2Q_mk, hcos2Q_mk, hsin2Q_mk, hsin2Q_mk, hcos2Q_mk]
        have : 2 * (θ1 + θ2) = 2 * θ1 + 2 * θ2 := by ring
        rw [this, Real.sin_add]; ring
  }
  obtain ⟨φ, hφ⟩ := addMonoidHom_extend H.subtype H.subtype_injective φ_H
  have hφ_arcsin : ∀ (u : AlgReal) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1),
      φ (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ)))) = phi0 u hu0 hu1 := by
    intro u hu0 hu1
    have hcos_eq : Real.cos (2 * Real.arcsin (Real.sqrt (u : ℝ))) = 1 - 2 * (u : ℝ) := by
      rw [Real.cos_two_mul', Real.sin_arcsin (by linarith [Real.sqrt_nonneg (u : ℝ)])
        (by rw [Real.sqrt_le_one]; linarith), Real.sq_sqrt hu0.le]
      have hsq : Real.cos (Real.arcsin (Real.sqrt (u : ℝ))) ^ 2 = 1 - (u : ℝ) := by
        rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith [Real.sq_sqrt hu0.le]), Real.sq_sqrt hu0.le]
      linarith
    have hsin_eq : Real.sin (2 * Real.arcsin (Real.sqrt (u : ℝ))) =
        2 * Real.sqrt ((u : ℝ) * (1 - (u : ℝ))) := by
      rw [Real.sin_two_mul, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (u : ℝ)])
        (by rw [Real.sqrt_le_one]; linarith), Real.cos_arcsin, Real.sq_sqrt hu0.le,
        Real.sqrt_mul hu0.le]
      ring
    have hmem : (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ))) : AngleModPi) ∈ H := by
      show cos2Q (QuotientAddGroup.mk _) ∈ AlgReal ∧ sin2Q (QuotientAddGroup.mk _) ∈ AlgReal
      rw [hcos2Q_mk, hsin2Q_mk, hcos_eq, hsin_eq]
      refine ⟨?_, ?_⟩
      · exact AlgReal.sub_mem AlgReal.one_mem (AlgReal.mul_mem (AlgReal.natCast_mem 2) u.2)
      · exact AlgReal.mul_mem (AlgReal.natCast_mem 2)
          (sqrt_mem_algReal (x := u * (1 - u)) (by rw [coe_mul_alg, coe_sub_alg, coe_one_alg]; nlinarith))
    have h1 := hφ ⟨QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ))), hmem⟩
    change φ (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ)))) = Φ (toS1K ⟨_, hmem⟩) at h1
    rw [h1, ← hΦ_arcsin u hu0 hu1]
    congr 1
    apply S1K.ext <;> apply algReal_ext
    · change cos2Q (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ)))) = ((1 - 2 * u : AlgReal) : ℝ)
      rw [hcos2Q_mk, coe_sub_alg, coe_one_alg, coe_mul_alg, coe_two_alg]
      exact hcos_eq
    · change sin2Q (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ)))) =
        ((2 * algSqrt (u * (1 - u)) _ : AlgReal) : ℝ)
      rw [hsin2Q_mk, coe_mul_alg, coe_two_alg, algSqrt_coe, coe_mul_alg, coe_sub_alg, coe_one_alg]
      exact hsin_eq
  -- AlgReal-linear retraction πK : ℝ →ₗ[AlgReal] AlgReal
  have hinj_alg : LinearMap.ker (Algebra.linearMap AlgReal ℝ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective AlgReal ℝ)
  obtain ⟨πK, hπK⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap AlgReal ℝ) hinj_alg
  have hπK_coe : ∀ k : AlgReal, πK (k : ℝ) = k := fun k => LinearMap.congr_fun hπK k
  -- Build Z-bilinear map ℝ →ₗ[ℤ] AngleModPi →ₗ[ℤ] X and lift to DehnSpace
  let B : ℝ →ₗ[ℤ] AngleModPi →ₗ[ℤ] X := {
    toFun := fun r => {
      toFun := fun q => (πK r) • φ q
      map_add' := fun q1 q2 => by rw [map_add, smul_add]
      map_smul' := fun n q => by
        simp only [RingHom.id_apply, map_zsmul]
        rw [smul_comm]
    }
    map_add' := fun r1 r2 => by ext q; simp [map_add, add_smul]
    map_smul' := fun n r => by
      ext q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
      have hn : πK (n • r) = (n : AlgReal) * πK r := by
        rw [← Int.cast_smul_eq_zsmul AlgReal n r, map_smul, smul_eq_mul]
      rw [hn, mul_smul, Int.cast_smul_eq_zsmul AlgReal n _]
  }
  let Ψ : DehnSpace →+ X := (TensorProduct.lift B).toAddMonoidHom
  have hΨ_tmul : ∀ (k : AlgReal) (q : AngleModPi),
      Ψ (TensorProduct.tmul ℤ (k : ℝ) q) = k • φ q := by
    intro k q
    change B (k : ℝ) q = k • φ q
    dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hπK_coe]
  refine ⟨Ψ, fun x y z hx hy hz => ?_⟩
  rw [tetDehn_orthTet hx hy hz, map_sub, map_add]
  let u : AlgReal := z ^ 2 / (y ^ 2 + z ^ 2)
  let v : AlgReal := x ^ 2 / (y ^ 2 + x ^ 2)
  have hu0 : 0 < (u : ℝ) := orthParam_pos hy hz
  have hu1 : (u : ℝ) < 1 := orthParam_lt_one hy hz
  have hv0 : 0 < (v : ℝ) := orthParam_pos hy hx
  have hv1 : (v : ℝ) < 1 := orthParam_lt_one hy hx
  let L0 : AlgReal := algSqrt (x ^ 2 + y ^ 2 + z ^ 2) (by simp only [coe_add_alg, coe_pow_alg]; positivity)
  have hL0_coe : (L0 : ℝ) = Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) := by
    simp only [L0, algSqrt_coe, coe_add_alg, coe_pow_alg]
  rw [← hL0_coe]
  change Ψ (TensorProduct.tmul ℤ (x : ℝ) (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (u : ℝ))))) +
      Ψ (TensorProduct.tmul ℤ (z : ℝ) (QuotientAddGroup.mk (Real.arcsin (Real.sqrt (v : ℝ))))) -
      Ψ (TensorProduct.tmul ℤ (L0 : ℝ) (QuotientAddGroup.mk (Real.arcsin (Real.sqrt ((u * v : AlgReal) : ℝ))))) =
    (x * z / y) • T u v hu0 hu1 hv0 hv1
  rw [hΨ_tmul, hΨ_tmul, hΨ_tmul,
    hφ_arcsin u hu0 hu1, hφ_arcsin v hv0 hv1,
    hφ_arcsin (u * v) (mul_pos_alg hu0 hv0) (mul_lt_one_alg hu0 hu1 hv0 hv1)]
  dsimp only [phi0]
  rw [smul_smul, smul_smul, smul_smul]
  have hc1 : x * algSqrt (u / (1 - u))
      (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg hu0.le (by linarith)) = x * z / y := by
    apply algReal_ext
    simp only [u, coe_mul_alg, coe_div_alg, coe_sub_alg, coe_add_alg, coe_pow_alg, coe_one_alg, algSqrt_coe]
    have h1u : 1 - (z : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2) = (y : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2) := by
      have hne : (y : ℝ) ^ 2 + (z : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1u, div_div_div_cancel_right₀ (by positivity), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hz.le, Real.sqrt_sq hy.le]
    ring
  have hc2 : z * algSqrt (v / (1 - v))
      (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]; exact div_nonneg hv0.le (by linarith)) = x * z / y := by
    apply algReal_ext
    simp only [v, coe_mul_alg, coe_div_alg, coe_sub_alg, coe_add_alg, coe_pow_alg, coe_one_alg, algSqrt_coe]
    have h1v : 1 - (x : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2) = (y : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2) := by
      have hne : (y : ℝ) ^ 2 + (x : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1v, div_div_div_cancel_right₀ (by positivity), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hx.le, Real.sqrt_sq hy.le]
    ring
  have hc3 : L0 * algSqrt ((u * v) / (1 - u * v))
      (by rw [coe_div_alg, coe_sub_alg, coe_one_alg]
          exact div_nonneg (mul_pos_alg hu0 hv0).le (by linarith [mul_lt_one_alg hu0 hu1 hv0 hv1])) =
      x * z / y := by
    apply algReal_ext
    simp only [L0, u, v, coe_mul_alg, coe_div_alg, coe_sub_alg, coe_add_alg, coe_pow_alg, coe_one_alg, algSqrt_coe]
    have h1uv : 1 - (z : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2) * ((x : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2)) =
        (y : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) /
          (((y : ℝ) ^ 2 + (z : ℝ) ^ 2) * ((y : ℝ) ^ 2 + (x : ℝ) ^ 2)) := by
      have hne1 : (y : ℝ) ^ 2 + (z : ℝ) ^ 2 ≠ 0 := by positivity
      have hne2 : (y : ℝ) ^ 2 + (x : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne1, hne2]; ring
    rw [h1uv, div_mul_div_comm, div_div_div_cancel_right₀ (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le, Real.sqrt_sq hx.le, Real.sqrt_sq hy.le]
    have hsq : Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hy' : (y : ℝ) ≠ 0 := ne_of_gt hy
    field_simp [hsq, hy']
  rw [hc1, hc2, hc3, ← smul_add, ← smul_sub]
  congr 1
  exact (hf1_T u v hu0 hu1 hv0 hv1).symm

theorem solution_H2 : OMA.R_mo_370516_R1_H2_R1.H2 := by
  intro X hAdd hMod T h1 h2 h3 h4
  obtain ⟨Ψ, hΨ⟩ := @proof_H2 X hAdd hMod (fun u v _ _ _ _ => T u v)
    ⟨fun u v hu0 hu1 hv0 hv1 => h1 u v ⟨hu0, hu1⟩ ⟨hv0, hv1⟩,
     fun u v w hu0 hu1 hv0 hv1 hw0 hw1 => h2 u v w ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ ⟨hw0, hw1⟩,
     fun a b c ha hb hc => h3 a b c ha hb hc,
     fun a b c ha hb hc => h4 a b c ha hb hc⟩
  refine ⟨Ψ, fun x y z hx hy hz => ?_⟩
  have hot : (![![0, 0, 0], ![(x : ℝ), 0, 0], ![(x : ℝ), (y : ℝ), 0], ![(x : ℝ), (y : ℝ), (z : ℝ)]] : RTet) =
      orthTet x y z := by
    funext i; fin_cases i <;> rfl
  exact (congrArg (fun t => Ψ (tetDehn t)) hot).trans (hΨ x y z hx hy hz)

end OMA.P_mo_370516_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1.H2 :=
  OMA.P_mo_370516_R1_H2_R1_H2.solution_H2
