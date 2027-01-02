import OMAStatements.S_mo_460002_c2

open OMA.S_mo_460002_c2
open AddMonoidAlgebra

namespace OMA.A460002

variable {p n : ℕ} [Fact p.Prime] [NeZero n]

private theorem primeTwo : 2 ≤ p := (Fact.out : p.Prime).two_le

private theorem scatter_eq (k : ℕ) (x : Col p n) :
    AddMonoidAlgebra.mapDomain (fun i : ZMod n => (p : ZMod n) ^ k * i) x =
      x ^ (p ^ k) := by
  have hx := AddMonoidAlgebra.sum_coeff_single x
  conv_lhs => rw [← hx, AddMonoidAlgebra.mapDomain_sum]
  conv_rhs => rw [← hx]
  haveI : ExpChar (Col p n) p :=
    ExpChar.of_injective_algebraMap' (ZMod p) p
  simp only [Finsupp.sum, sum_pow_char_pow p k]
  apply Finset.sum_congr rfl
  intro i hi
  simp [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow, ZMod.pow_card_pow, nsmul_eq_mul]

private def exponent (t k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (p ^ t) ^ i

private theorem exponent_add (t a b : ℕ) :
    exponent (p := p) t (a+b) = exponent (p := p) t a +
      exponent (p := p) t b * p ^ (t*a) := by
  simp [exponent, Finset.sum_range_add, pow_add, Finset.sum_mul, pow_mul, mul_comm]

private theorem chain_run (t k : ℕ) (x : Col p n) :
    (chain t k).run x = x ^ exponent (p := p) t k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [chain]
    split
    · subst k
      simp [Circuit.run, exponent]
    · rename_i hk
      have hh : k / 2 < k := by omega
      have htwice : (Circuit.pipe (chain t (k/2))
          (.conv .inp (.scatter (t*(k/2)) .inp))).run x =
          x ^ exponent (p := p) t (k/2+k/2) := by
        simp only [Circuit.run, ih _ hh, scatter_eq, exponent_add, ← pow_mul, ← pow_add]
      split
      · rename_i he
        rw [htwice]
        congr 2
        omega
      · rename_i he
        change x * AddMonoidAlgebra.mapDomain _ (Circuit.run _ x) = _
        rw [htwice, scatter_eq, ← pow_mul]
        conv_rhs => rw [show k = 1 + (k/2+k/2) by omega, exponent_add]
        have h : exponent (p := p) t 1 = 1 := by simp [exponent]
        rw [h, Nat.mul_one, pow_add, pow_one]

private theorem chain_bound (t k : ℕ) :
    (chain t k).cost ≤ 4 * Nat.log 2 k + 4 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [chain]
    split
    · simp [Circuit.cost]
    · rename_i hk
      by_cases h : k < 2
      · have : k = 1 := by omega
        subst k
        simp [Circuit.cost, chain]
      · have hl := Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ k)
        have hh := ih (k/2) (by omega)
        split <;> simp [Circuit.cost] <;> omega

private theorem telescopes (k : ℕ) :
    1 + (p - 1) * exponent (p := p) 1 k = p ^ k := by
  have hp := primeTwo (p := p)
  induction k with
  | zero => simp [exponent]
  | succ k ih =>
    rw [exponent_add]
    have h : exponent (p := p) 1 1 = 1 := by simp [exponent]
    rw [h]
    simp only [one_mul, Nat.mul_add]
    rw [← Nat.add_assoc, ih, pow_succ]
    have h' : p = p - 1 + 1 := by omega
    calc
      _ = p ^ k * (p-1+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p-1), Nat.add_comm]
      _ = _ := by rw [← h']

private theorem candidate_run (a d : ℕ) (x : Col p n) :
    x * (candidate p a d).run x * x ^ (p ^ a) = x ^ (p ^ (a+(d+1))) := by
  have hp := primeTwo (p := p)
  have hv : x * x ^ (p-2) = x ^ (p-1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h0 : exponent (p := p) 0 (p-2) = p-2 := by simp [exponent]
  simp only [candidate, Circuit.run, chain_run, scatter_eq, h0, hv]
  nth_rw 1 [← pow_one x]
  simp only [← pow_mul, ← pow_add]
  congr 1
  rw [← Nat.add_assoc 1]
  change 1 + (p-1) * exponent (p := p) 1 a +
    ((p-2) + (p-1) * exponent (p := p) 1 d * p^1) * p^a + p^a = _
  rw [telescopes, pow_add, pow_succ p d]
  have hd := telescopes (p := p) d
  have hbase : 2 + (p-2) = p := by omega
  rw [show p^a + ((p-2) + (p-1) * exponent (p := p) 1 d * p^1) * p^a + p^a =
      p^a * ((2 + (p-2)) + ((p-1) * exponent (p := p) 1 d) * p) by simp [pow_one]; ring]
  rw [hbase]
  convert congrArg (fun m : ℕ => p^a * (m*p)) hd using 1
  ring

private noncomputable def matrices : Col p n →+* Matrix (ZMod n) (ZMod n) (ZMod p) where
  toFun := mat
  map_zero' := by ext i j; simp [mat, Matrix.circulant]
  map_one' := by
    classical
    ext i j
    simp only [mat, Matrix.circulant_apply, Matrix.one_apply]
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single_apply]
    have hz : (0 : ZMod n) = i - j ↔ i = j := eq_comm.trans sub_eq_zero
    simp only [hz]
  map_add' x y := by ext i j; simp [mat, Matrix.circulant]
  map_mul' x y := by
    classical
    ext i j
    simp only [mat, Matrix.circulant_apply, Matrix.mul_apply,
      AddMonoidAlgebra.coeff_mul_apply_right]
    rw [Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ (fun k => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    congr 2
    abel

private theorem mat_injective : Function.Injective (mat (p := p) (n := n)) := by
  intro x y h
  ext i
  simpa [mat, Matrix.circulant] using congrArg (fun m => m i 0) h

end OMA.A460002

open OMA.A460002 in
theorem OMA.solution : type_of% @OMA.S_mo_460002_c2.main := by
  intro p n hp hn
  classical
  constructor
  · let f : Fin (n+1) → ZMod n := fun i => (p : ZMod n)^i.val
    have h : ¬ Function.Injective f := by
      intro hf
      have := Fintype.card_le_of_injective f hf
      simp at this
    rw [Function.not_injective_iff] at h
    obtain ⟨i,j,hij,hnij⟩ := h
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hnij.symm (by omega)
    refine ⟨i.val, j.val-i.val-1, by omega, ?_⟩
    convert hij using 2
    omega
  · intro a d had hcollision
    refine ⟨?_, ?_⟩
    · have ha := chain_bound 1 a
      have hd := chain_bound 1 d
      have hu := chain_bound 0 (p-2)
      have hla := Nat.log_mono_right (b := 2) (show a ≤ n by omega)
      have hld := Nat.log_mono_right (b := 2) (show d ≤ n by omega)
      have hlp := Nat.log_mono_right (b := 2) (show p-2 ≤ p by omega)
      simp only [candidate, Circuit.cost]
      omega
    · intro x y
      have hpow : x ^ (p ^ a) = x ^ (p ^ (a+(d+1))) := by
        simp only [← scatter_eq, hcollision]
      have hxy : mat x * mat y * mat (x ^ (p^a)) = mat (x ^ (p^a)) := by
        change matrices x * matrices y * matrices (x ^ (p^a)) = matrices (x ^ (p^a))
        rw [← map_mul, ← map_mul, candidate_run, ← hpow]
      have hunit (hx : IsUnit (mat x)) : x*y = 1 := by
        apply mat_injective
        have hu : IsUnit (mat (x ^ (p^a))) := by
          change IsUnit (matrices (x ^ (p^a)))
          rw [map_pow]
          exact hx.pow _
        change matrices (x*y) = matrices 1
        rw [map_mul, map_one]
        change matrices x * matrices y * matrices (x ^ (p^a)) = matrices (x ^ (p^a)) at hxy
        apply hu.mul_right_cancel
        rw [one_mul]
        exact hxy
      refine ⟨⟨hunit, ?_⟩, ?_⟩
      · intro h
        exact (isUnit_iff_exists_inv.mpr ⟨y, h⟩).map matrices
      · intro hx
        have h := hunit hx
        change matrices x * matrices y = 1 ∧ matrices y * matrices x = 1
        rw [← map_mul, ← map_mul, mul_comm y x, h, map_one]
        exact ⟨rfl, rfl⟩
