import OMAStatements.S_mo_153608_c2

open OMA.S_mo_153608_c2
open scoped BigOperators

namespace Race153608

variable {A : Type} [Ring A] [Algebra ℂ A] (F : Calculus A)

def ip (x y : A) : ℂ := F.I (F.C x * F.S y)

theorem sum_left {ι : Type} (s : Finset ι) (x : ι → A) (y : A) :
    ip F (∑ i ∈ s, x i) y = ∑ i ∈ s, ip F (x i) y := by
  simp [ip, Finset.sum_mul]

theorem sum_right {ι : Type} (s : Finset ι) (x : A) (y : ι → A) :
    ip F x (∑ i ∈ s, y i) = ∑ i ∈ s, ip F x (y i) := by
  simp [ip, Finset.mul_sum]

theorem add_left (x y z : A) : ip F (x+y) z = ip F x z + ip F y z := by
  simp [ip, add_mul]

theorem sub_left (x y z : A) : ip F (x-y) z = ip F x z - ip F y z := by
  simp [ip, sub_mul]

theorem add_right (x y z : A) : ip F x (y+z) = ip F x y + ip F x z := by
  simp [ip, mul_add]

theorem sub_right (x y z : A) : ip F x (y-z) = ip F x y - ip F x z := by
  simp [ip, mul_sub]

theorem neg_right (x y : A) : ip F x (-y) = -ip F x y := by
  simp [ip]

theorem diff_adj (x y : A) (hx : x ∈ F.test) :
    ip F (db F x) y = -ip F x (F.S (F.d (F.S y))) := by
  have h := F.stokes (F.test_mul (F.conj_test hx) (F.S y))
  rw [F.deriv, map_add] at h
  have hp (z : A) : F.I (F.P (F.C x) * z) = F.I (F.C x * F.P z) := by
    rw [← F.top_even (F.P (F.C x) * z), map_mul, F.parity_sq]
  rw [hp] at h
  simpa [ip, db, F.conj_conj, F.star_sq] using eq_neg_of_add_eq_zero_left h

theorem mul_adj (a x y : A) (ha : a ∈ F.forms 0 1) :
    ip F (a*x) y = ip F x (F.S (F.C a * F.S y)) := by
  have hc : F.C a ∈ F.forms 1 0 := F.conj_deg ha
  unfold ip
  rw [map_mul F.C a x, F.star_sq, F.odd_mul hc (F.C x), mul_assoc,
    ← F.top_even (F.P (F.C x) * (F.C a * F.S y)), map_mul F.P (F.P (F.C x)), F.parity_sq]

theorem sep (y : A) (h : ∀ x, x ∈ F.test → ip F x y = 0) : y = 0 := by
  apply F.localize
  intro f hf ht
  have hy : y*f ∈ F.test := by
    rw [← F.central hf y]
    exact F.test_mul ht y
  by_contra hn
  have hz : ip F (y*f) (y*f) = 0 := by
    have htest : (y*f)*F.C f ∈ F.test := F.test_mul hy _
    simpa [ip, F.star_scalar hf, F.conj_conj, mul_assoc, F.central hf (F.S y)]
      using h _ htest
  have hh := F.positive hy hn
  change 0 < (ip F (y*f) (y*f)).re at hh
  rw [hz] at hh
  simpa using hh

end Race153608

open Race153608

theorem OMA.solution : type_of% @OMA.S_mo_153608_c2.main := by
  classical
  intro A _ _ F r a ha _
  let T : Vec r A → Vec r A := fun v => -starE F (Dprime F a (starE F v))
  let B : Mat r A → Mat r A := fun b => -starEnd F (DprimeEnd F a (starEnd F b))
  have ht (v : Vec r A) (i : Fin r) :
      T v i = -(F.S (F.d (F.S (v i))) - ∑ k, F.S (F.C (a k i) * F.S (v k))) := by
    simp [T, starE, Dprime]
  have hb (b : Mat r A) (i j : Fin r) :
      B b i j = -(F.S (F.d (F.S (b i j))) -
        (∑ k, F.S (F.C (a k i) * F.S (b k j))) +
        ∑ k, F.S (F.C (a j k) * F.S (b i k))) := by
    simp [B, starEnd, DprimeEnd, Dprime, col]
  have he (v w : Vec r A) (hv : ∀ i, v i ∈ F.test) :
      innerE F (Dbar F a v) w = innerE F v (T w) := by
    change (∑ i, ip F (Dbar F a v i) (w i)) = ∑ i, ip F (v i) (T w i)
    simp only [Dbar, ht, add_left, sum_left, diff_adj F _ _ (hv _), mul_adj F _ _ _ (ha _ _),
      neg_right, sub_right, sum_right, neg_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i k => ip F (v k) (F.S (F.C (a i k) * F.S (w i))))]
    abel
  have hm (b c : Mat r A) (hbtest : ∀ i j, b i j ∈ F.test) :
      innerEnd F (DbarEnd F a b) c = innerEnd F b (B c) := by
    change (∑ j, ∑ i, ip F (DbarEnd F a b i j) (c i j)) =
      ∑ j, ∑ i, ip F (b i j) (B c i j)
    simp only [DbarEnd, sub_left, sum_left, hb, neg_right, add_right, sub_right, sum_right,
      neg_add, neg_sub, mul_adj F _ _ _ (ha _ _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hcol : (∑ j, ∑ i, ip F (Dbar F a (col b j) i) (c i j)) =
        ∑ j, (-(∑ i, ip F (b i j) (F.S (F.d (F.S (c i j))))) +
        ∑ i, ∑ k, ip F (b i j) (F.S (F.C (a k i) * F.S (c k j)))) := by
      apply Finset.sum_congr rfl
      intro j _
      have h := he (col b j) (col c j) (fun i => hbtest i j)
      simp only [innerE, col, show ∀ x y, F.I (F.C x * F.S y) = ip F x y from fun _ _ => rfl,
        ht, neg_right, sub_right, sum_right, neg_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h
      rw [h]
      abel
    rw [hcol]
    have hswap : (∑ j, ∑ i, ∑ k, ip F (b i k) (F.S (F.C (a k j) * F.S (c i j)))) =
        ∑ j, ∑ i, ∑ k, ip F (b i j) (F.S (F.C (a j k) * F.S (c i k))) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [hswap]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  refine ⟨T, B, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro L
    refine ⟨fun h => ?_, fun h => h.symm ▸ (fun v hv w => he v w hv)⟩
    funext y i
    apply sub_eq_zero.mp
    apply sep F
    intro x hx
    let v : Vec r A := fun j => if j = i then x else 0
    have hv (j) : v j ∈ F.test := by
      by_cases hj : j = i <;> simp [v, hj, hx]
    have hEq := (h v hv y).symm.trans (he v y hv)
    have eval (w : Vec r A) : innerE F v w = ip F x (w i) := by
      simp [innerE, v, apply_ite, ite_mul, ip]
    rw [eval, eval] at hEq
    rw [sub_right, hEq, sub_self]
  · intro L
    refine ⟨fun h => ?_, fun h => h.symm ▸ (fun b hbt c => hm b c hbt)⟩
    funext y i j
    apply sub_eq_zero.mp
    apply sep F
    intro x hx
    let b : Mat r A := fun k l => if l = j then if k = i then x else 0 else 0
    have hbt (k l) : b k l ∈ F.test := by
      by_cases hk : k = i <;> by_cases hl : l = j <;> simp [b, hk, hl, hx]
    have hEq := (h b hbt y).symm.trans (hm b y hbt)
    have eval (w : Mat r A) : innerEnd F b w = ip F x (w i j) := by
      simp [innerEnd, innerE, col, b, apply_ite, ite_mul, ip]
    rw [eval, eval] at hEq
    rw [sub_right, hEq, sub_self]
  · intro p q β hβ
    constructor
    · intro i j
      have hd (x : A) (hx : x ∈ F.forms p q) :
          F.S (F.d (F.S x)) ∈ F.forms p ((q : ℤ)-1) := by
        convert F.star_deg (F.d_deg (F.star_deg hx)) using 1 <;> ring_nf
      have hc (k l : Fin r) (x : A) (hx : x ∈ F.forms p q) :
          F.S (F.C (a k l) * F.S x) ∈ F.forms p ((q : ℤ)-1) := by
        convert F.star_deg (F.wedge (F.conj_deg (ha k l)) (F.star_deg hx)) using 1 <;> ring_nf
      rw [hb]
      exact (F.forms _ _).neg_mem ((F.forms _ _).add_mem
        ((F.forms _ _).sub_mem (hd _ (hβ i j)) (Submodule.sum_mem _ fun k _ => hc k i _ (hβ k j)))
        (Submodule.sum_mem _ fun k _ => hc j k _ (hβ i k)))
    · intro u hu i
      have hprod (x : A) (j : Fin r) :
          F.d (x * u j) = F.d x * u j + F.d (u j) * x := by
        rw [F.deriv, ← F.odd_mul (by simpa using F.d_deg (hu j))]
      have hs (j : Fin r) :
          F.S.symm (T (unstarE F u) j) = -Dprime F a u j := by
        simp [T, starE, unstarE, Dprime]
      change (∑ j, -F.S (DprimeEnd F a (starEnd F β) i j) * u j) =
        -F.S (Dprime F a (starE F (act β u)) i) -
        ∑ k, F.S (F.S.symm (T (unstarE F u) k) * F.S (β i k))
      simp only [hs, ← map_neg, ← F.star_scalar (hu _), ← map_sum, ← map_sub]
      congr 1
      simp only [DprimeEnd, Dprime, starEnd, col, starE, act, map_sum, F.star_scalar (hu _),
        hprod, Finset.mul_sum, Finset.sum_mul, add_mul, sub_mul, neg_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_assoc]
      simp only [F.central (hu _) (F.S (β i _))]
      rw [show (∑ j, ∑ k, F.C (a k i) * (F.S (β k j) * u j)) =
          ∑ k, ∑ j, F.C (a k i) * (F.S (β k j) * u j) from Finset.sum_comm]
      rw [show (∑ j, ∑ k, F.C (a j k) * (F.S (β i k) * u j)) =
          ∑ k, ∑ j, F.C (a j k) * (F.S (β i k) * u j) from Finset.sum_comm]
      abel
