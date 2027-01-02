import OMAStatements.S_mo_411878_c3

/-!
The cylinder argument follows mo-411878-c2. The binomial kernel and the
first-hit decomposition give the generating function quotient. A harmonic
lower bound on return probabilities gives the atom at infinity.
-/

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_411878_c3

namespace OMA.P_mo_411878_c3

private theorem chooseInt_succ (n : ℕ) (k : ℤ) :
    chooseInt (n+1) k = chooseInt n (k-1) + chooseInt n k := by
  by_cases hn : k < 0
  · have h : k-1 < 0 := by omega
    simp [chooseInt, hn, h]
  by_cases hz : k = 0
  · subst k
    norm_num [chooseInt]
  have hk : ¬ k-1 < 0 := by omega
  have he : k.toNat = (k-1).toNat + 1 := by omega
  simp only [chooseInt, hn, hk, if_false, he, Nat.choose_succ_succ']

private theorem chooseInt_zero (k : ℤ) :
    chooseInt 0 k = if k = 0 then 1 else 0 := by
  by_cases hn : k < 0
  · have h : k ≠ 0 := by omega
    simp [chooseInt, hn, h]
  by_cases hz : k = 0
  · simp [hz, chooseInt]
  have hp : 0 < k.toNat := by omega
  simp [chooseInt, hn, hz, Nat.choose_eq_zero_of_lt hp]

private theorem kernel_zero (x : Point) :
    kernel 0 x = if x = 0 then 1 else 0 := by
  rcases x with ⟨a,b⟩
  by_cases hx : (a+b) % 2 = 0
  · have he : ((a+b)/2 = 0 ∧ (a-b)/2 = 0) ↔ a = 0 ∧ b = 0 := by omega
    simp only [kernel, kernelCount, hx, if_true,
      pow_zero, one_mul, Nat.mul_zero, Nat.cast_zero, zero_add, chooseInt_zero]
    split <;> split <;> simp_all [Prod.mk_eq_zero]
  · have hz : (a,b) ≠ (0 : Point) := by
      intro h
      exact hx (by simpa using congrArg (fun p : Point => (p.1 + p.2) % 2) h)
    simp [kernel, kernelCount, hx, hz]

private def u : Fin 4 → ℤ := ![1,0,1,0]
private def v : Fin 4 → ℤ := ![1,0,0,1]

private theorem adv_diag (x : Point) (d : Move) :
    (advance x d).1 + (advance x d).2 = x.1 + x.2 + 2*(u d.2 - u d.1) ∧
    (advance x d).1 - (advance x d).2 = x.1 - x.2 + 2*(v d.2 - v d.1) := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [advance, step, u, v, Prod.fst_add, Prod.snd_add] <;>
    omega

private theorem adv_parity (x : Point) (d : Move) :
    ((advance x d).1 + (advance x d).2) % 2 = (x.1 + x.2) % 2 := by
  rw [(adv_diag x d).1]
  omega

private def diagonal (n : ℕ) (z : ℤ) : ℕ := chooseInt (2*n) ((n : ℤ)+z)

private theorem diagonal_succ (n : ℕ) (z : ℤ) :
    diagonal (n+1) z = diagonal n (z-1) + 2*diagonal n z + diagonal n (z+1) := by
  simp only [diagonal, Nat.cast_add, Nat.cast_one]
  rw [show 2*(n+1) = (2*n+1)+1 by omega, chooseInt_succ, chooseInt_succ, chooseInt_succ]
  rw [show (n : ℤ)+1+z-1-1 = n+(z-1) by ring,
    show (n : ℤ)+1+z-1 = n+z by ring, show (n : ℤ)+1+z = n+(z+1) by ring]
  ring

private theorem kernelCount_succ (n : ℕ) (x : Point) :
    kernelCount (n+1) x = ∑ d : Move, kernelCount n (advance x d) := by
  by_cases h : (x.1+x.2) % 2 = 0
  · let p := (x.1+x.2)/2
    let q := (x.1-x.2)/2
    have oneMove (d : Move) : kernelCount n (advance x d) =
        diagonal n (p + (u d.2-u d.1)) * diagonal n (q + (v d.2-v d.1)) := by
      have hp : (advance x d).1 + (advance x d).2 = x.1+x.2+2*(u d.2-u d.1) :=
        (adv_diag x d).1
      have hq : (advance x d).1 - (advance x d).2 = x.1-x.2+2*(v d.2-v d.1) :=
        (adv_diag x d).2
      have hp' : ((advance x d).1 + (advance x d).2)/2 = p + (u d.2-u d.1) := by
        dsimp [p]
        omega
      have hq' : ((advance x d).1 - (advance x d).2)/2 = q + (v d.2-v d.1) := by
        dsimp [q]
        omega
      simp only [kernelCount, adv_parity, h, if_true, hp', hq', diagonal]
    calc
      kernelCount (n+1) x = diagonal (n+1) p * diagonal (n+1) q := by
        simp [kernelCount, h, diagonal, p, q]
      _ = ∑ d : Move, diagonal n (p + (u d.2-u d.1)) *
            diagonal n (q + (v d.2-v d.1)) := by
        rw [diagonal_succ, diagonal_succ, Fintype.sum_prod_type]
        simp [Fin.sum_univ_succ, u, v, sub_eq_add_neg]
        ring
      _ = _ := Finset.sum_congr rfl fun d _ => (oneMove d).symm
  · simp [kernelCount, adv_parity, h]

private theorem kernel_succ (n : ℕ) (x : Point) :
    kernel (n+1) x = ∑ d : Move, (16 : ℝ≥0∞)⁻¹ * kernel n (advance x d) := by
  simp only [kernel, kernelCount_succ, Nat.cast_sum, Finset.mul_sum, pow_succ', mul_assoc]

private noncomputable def absorb : ℕ → Point → ℝ≥0∞
  | 0, x => if x = 0 then 1 else 0
  | n+1, x => if x = 0 then 0 else
      ∑ d : Move, (16 : ℝ≥0∞)⁻¹ * absorb n (advance x d)

private theorem renewal (n : ℕ) (x : Point) :
    kernel n x = ∑ j ∈ Finset.range (n+1), absorb j x * kernel (n-j) 0 := by
  induction n generalizing x with
  | zero => simp [kernel_zero, absorb]
  | succ n ih =>
    by_cases hx : x = 0
    · subst x
      rw [Finset.sum_range_succ']
      simp [absorb]
    · rw [Finset.sum_range_succ']
      simp only [absorb, if_neg hx, zero_mul, add_zero, Nat.add_sub_add_right]
      rw [kernel_succ]
      simp_rw [ih]
      simp only [Finset.sum_mul, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_comm

private theorem absorb_eq_collision (n : ℕ) (x : Point) :
    absorb n x = collisionMass x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [collisionMass, absorb, kernel_zero]
    | succ n =>
      rw [collisionMass]
      symm
      apply ENNReal.sub_eq_of_eq_add'
      · unfold kernel
        finiteness
      have he (j : Fin (n+1)) :
          collisionMass x j * kernel (n+1-j) 0 = absorb j x * kernel (n+1-j) 0 := by
        rw [ih j j.isLt]
      simp_rw [he]
      rw [Fin.sum_univ_eq_sum_range (fun j => absorb j x * kernel (n+1-j) 0)]
      conv_lhs => rw [renewal, Finset.sum_range_succ]
      simp [kernel_zero, add_comm]

private theorem cauchy (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * (∑' n, g n) =
      ∑' n, ∑ j ∈ Finset.range (n+1), f j * g (n-j) := by
  calc
    _ = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
      rw [ENNReal.tsum_prod (f := fun i j => f i * g j)]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = ∑' p : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n,
          f (p.2 : ℕ × ℕ).1 * g (p.2 : ℕ × ℕ).2 :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq _).symm
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro n
      change (∑' b : ↥(Finset.HasAntidiagonal.antidiagonal n),
        f (b : ℕ × ℕ).1 * g (b : ℕ × ℕ).2) = _
      calc
        _ = ∑ b : ↥(Finset.HasAntidiagonal.antidiagonal n),
              f (b : ℕ × ℕ).1 * g (b : ℕ × ℕ).2 := tsum_fintype _
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2 :=
          Finset.sum_finset_coe (fun p : ℕ × ℕ => f p.1 * g p.2) _
        _ = _ := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => f i * g j) n

private noncomputable def centralWeight (n : ℕ) : ℝ :=
    (n.centralBinom : ℝ) / 4^n

private theorem centralWeight_succ (n : ℕ) :
    ((n : ℝ)+1) * centralWeight (n+1) =
      ((n : ℝ)+1/2) * centralWeight n := by
  have h : ((n : ℝ)+1) * ((n+1).centralBinom : ℝ) =
      2 * (2*(n : ℝ)+1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralWeight
  rw [pow_succ]
  calc
    _ = (((n : ℝ)+1) * ((n+1).centralBinom : ℝ)) / (4^n*4) := by ring
    _ = _ := by rw [h]; ring

private theorem centralWeight_lower (n : ℕ) :
    1 ≤ (4*(n : ℝ)+1) * centralWeight n ^ 2 := by
  induction n with
  | zero => norm_num [centralWeight]
  | succ n ih =>
    have hsq := congrArg (fun y : ℝ => y^2) (centralWeight_succ n)
    simp only [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n : ℝ)+1)^2)
    · calc
        ((n : ℝ)+1)^2 * 1 ≤ ((n : ℝ)+1)^2 * ((4*n+1)*centralWeight n^2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ ≤ (4*((n : ℝ)+1)+1) * (((n : ℝ)+1/2) * centralWeight n)^2 := by
          calc
            _ ≤ ((n : ℝ)+1)^2 * ((4*n+1)*centralWeight n^2) +
                  (1/4)*centralWeight n^2 := le_add_of_nonneg_right (by positivity)
            _ = _ := by ring
        _ = ((n : ℝ)+1)^2 * ((4*((n : ℝ)+1)+1)*centralWeight (n+1)^2) := by
          rw [← hsq]
          ring

private theorem kernel_origin_real (n : ℕ) :
    (kernel n 0).toReal = centralWeight n ^ 2 := by
  have hn : ¬ (n : ℤ) < 0 := by omega
  simp [kernel, kernelCount, chooseInt, hn, centralWeight, Nat.centralBinom,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, div_pow, ← pow_mul]
  rw [show (4 : ℝ) ^ (n*2) = 16^n by rw [mul_comm, pow_mul]; norm_num]
  ring

private theorem kernel_origin_diverges : (∑' n, kernel n 0) = ∞ := by
  by_contra h
  have hs := (ENNReal.summable_toReal h).mul_left (4 : ℝ)
  have hb (n : ℕ) : (1 : ℝ) / (n+1) ≤ 4*(kernel n 0).toReal := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2
    rw [kernel_origin_real]
    calc
      1 ≤ (4*(n : ℝ)+1)*centralWeight n^2 := centralWeight_lower n
      _ ≤ _ := by
        calc
          _ ≤ (4*((n : ℝ)+1))*centralWeight n^2 := by
            gcongr
            linarith
          _ = _ := by ring
  have hh := Summable.of_nonneg_of_le (fun n => by positivity) hb hs
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1
    (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hh))

private noncomputable def weight : ℝ≥0∞ := (16 : ℝ≥0∞)⁻¹

private theorem weight_sum : ∑ _ : Move, weight = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  change (16 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = 1
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

private theorem kernel_le_one (n : ℕ) (x : Point) : kernel n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [kernel_zero]; split <;> simp
  | succ n ih =>
    rw [kernel_succ, ← weight_sum]
    apply Finset.sum_le_sum
    intro d _
    change weight * kernel n (advance x d) ≤ weight
    simpa only [mul_one] using mul_le_mul_right (ih (advance x d)) weight

private noncomputable def hitTotal (x : Point) : ℝ≥0∞ := ∑' n, absorb n x

private noncomputable def hitPart (n : ℕ) (x : Point) : ℝ≥0∞ :=
    ∑ k ∈ Finset.range n, absorb k x

private theorem absorb_single (n : ℕ) :
    absorb n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [absorb]

private theorem hitPart_le_one (n : ℕ) (x : Point) : hitPart n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [hitPart]
  | succ n ih =>
    unfold hitPart
    rw [Finset.sum_range_succ']
    by_cases h : x = 0
    · subst x
      simp [absorb]
    · simp only [absorb, h, if_false, add_zero]
      rw [Finset.sum_comm, ← weight_sum]
      apply Finset.sum_le_sum
      intro d _
      rw [← Finset.mul_sum]
      change weight * hitPart n (advance x d) ≤ weight
      simpa only [mul_one] using mul_le_mul_right (ih (advance x d)) weight

private theorem hitTotal_le_one (x : Point) : hitTotal x ≤ 1 := by
  rw [hitTotal, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => hitPart_le_one n x

/-- Probability that the first positive return occurs at time `n+1`. -/
private noncomputable def strictReturn (n : ℕ) : ℝ≥0∞ :=
    ∑ d : Move, weight * absorb n (advance 0 d)

private theorem sum_average (f : ℕ → Move → ℝ≥0∞) :
    (∑' n, ∑ d : Move, weight * f n d) = ∑ d : Move, weight * ∑' n, f n d := by
  calc
    _ = ∑' n, ∑' d : Move, weight * f n d :=
      tsum_congr fun n => (tsum_fintype _).symm
    _ = ∑' d : Move, ∑' n, weight * f n d := ENNReal.tsum_comm
    _ = _ := by rw [tsum_fintype]; simp only [ENNReal.tsum_mul_left]

private theorem strictReturn_total :
    (∑' n, strictReturn n) = ∑ d : Move, weight * hitTotal (advance 0 d) :=
  sum_average _

private theorem strictReturn_total_le_one : (∑' n, strictReturn n) ≤ 1 := by
  rw [strictReturn_total, ← weight_sum]
  apply Finset.sum_le_sum
  intro d _
  simpa only [mul_one] using mul_le_mul_right (hitTotal_le_one (advance 0 d)) weight

private theorem strictReturn_renewal (n : ℕ) :
    kernel (n+1) 0 = ∑ j ∈ Finset.range (n+1), strictReturn j * kernel (n-j) 0 := by
  rw [kernel_succ]
  simp_rw [renewal n]
  simp only [strictReturn, weight, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private noncomputable def visits (n : ℕ) : ℝ≥0∞ := ∑ k ∈ Finset.range n, kernel k 0

private theorem visits_step (n : ℕ) :
    visits (n+1) ≤ 1 + (∑' j, strictReturn j) * visits n := by
  let cap : ℕ → ℝ≥0∞ := fun k => if k < n then kernel k 0 else 0
  have hc : (∑' k, cap k) = visits n := by
    rw [visits, sum_eq_tsum_indicator]
    exact tsum_congr fun k => by simp [cap, Set.indicator_apply]
  rw [← hc, cauchy, visits, Finset.sum_range_succ', kernel_zero, if_pos rfl, add_comm 1]
  apply add_le_add_left
  calc
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k+1),
          strictReturn j * cap (k-j) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [strictReturn_renewal]
      apply Finset.sum_congr rfl
      intro j _
      have hkn := Finset.mem_range.mp hk
      have hsub : k-j < n := by omega
      simp [cap, hsub]
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- A defective return law would uniformly bound the expected visit count. -/
private theorem strictReturn_total_eq_one : (∑' n, strictReturn n) = 1 := by
  by_contra hn
  let r : ℝ≥0∞ := ∑' n, strictReturn n
  have hr : r < 1 := lt_of_le_of_ne strictReturn_total_le_one hn
  have hpos : 0 < 1-r := tsub_pos_of_lt hr
  have hfin : 1-r ≠ ∞ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞) tsub_le_self
  let c : ℝ≥0∞ := (1-r)⁻¹
  have hc : 1 + r*c = c := by
    calc
      _ = (1-r)*c + r*c := by rw [ENNReal.mul_inv_cancel hpos.ne' hfin]
      _ = ((1-r)+r)*c := by rw [add_mul]
      _ = c := by rw [tsub_add_cancel_of_le hr.le, one_mul]
  have hb (n : ℕ) : visits n ≤ c := by
    induction n with
    | zero => simp [visits]
    | succ n ih =>
      calc
        _ ≤ 1 + r * visits n := visits_step n
        _ ≤ 1 + r * c := add_le_add_right (mul_le_mul_right ih r) 1
        _ = c := hc
  have hsum : (∑' n, kernel n 0) ≤ c := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hb
  rw [kernel_origin_diverges] at hsum
  exact (not_le_of_gt (ENNReal.inv_lt_top.mpr hpos)) hsum

private theorem hitTotal_average (x : Point) (hx : x ≠ 0) :
    hitTotal x = ∑ d : Move, weight * hitTotal (advance x d) := by
  rw [hitTotal, tsum_eq_zero_add' ENNReal.summable]
  simp only [absorb, hx, if_false, zero_add]
  exact sum_average _

private theorem hitTotal_zero : hitTotal 0 = 1 := by
  simp [hitTotal, absorb_single]

private theorem hitTotal_move (x : Point) (hx : hitTotal x = 1) (d : Move) :
    hitTotal (advance x d) = 1 := by
  classical
  have hsum : (∑ e : Move, weight * hitTotal (advance x e)) = 1 := by
    by_cases h : x = 0
    · subst x
      rw [← strictReturn_total, strictReturn_total_eq_one]
    · rwa [← hitTotal_average x h]
  by_contra h
  have hd : weight * hitTotal (advance x d) < weight := by
    conv_rhs => rw [← mul_one weight]
    exact ENNReal.mul_lt_mul_right (by norm_num [weight]) (by norm_num [weight])
        (lt_of_le_of_ne (hitTotal_le_one _) h)
  let rest := (Finset.univ : Finset Move).erase d
  have hrest : (∑ e ∈ rest, weight * hitTotal (advance x e)) ≤ ∑ e ∈ rest, weight := by
    apply Finset.sum_le_sum
    intro e _
    simpa only [mul_one] using mul_le_mul_right (hitTotal_le_one (advance x e)) weight
  have hfin : (∑ e ∈ rest, weight * hitTotal (advance x e)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ hrest
    exact ENNReal.sum_ne_top.2 fun _ _ => by norm_num [weight]
  have hm : d ∈ (Finset.univ : Finset Move) := Finset.mem_univ _
  have hlt : (∑ e : Move, weight * hitTotal (advance x e)) < ∑ _ : Move, weight := by
    rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
    exact ENNReal.add_lt_add_of_le_of_lt hfin hrest hd
  rw [hsum, weight_sum] at hlt
  exact lt_irrefl _ hlt

private theorem hitTotal_diagonal (i j : ℤ) : hitTotal (i+j,i-j) = 1 := by
  let P (i j : ℤ) := hitTotal (i+j,i-j) = 1
  have upI (a b : ℤ) (h : P a b) : P (a+1) b := by
    have he : advance (a+b,a-b) (1,2) = (a+1+b,a+1-b) := by
      apply Prod.ext <;> simp [advance, step] <;> omega
    simpa only [P, he] using hitTotal_move (a+b,a-b) h (1,2)
  have downI (a b : ℤ) (h : P a b) : P (a-1) b := by
    have he : advance (a+b,a-b) (2,1) = (a-1+b,a-1-b) := by
      apply Prod.ext <;> simp [advance, step] <;> omega
    simpa only [P, he] using hitTotal_move (a+b,a-b) h (2,1)
  have upJ (a b : ℤ) (h : P a b) : P a (b+1) := by
    have he : advance (a+b,a-b) (1,3) = (a+(b+1),a-(b+1)) := by
      apply Prod.ext <;> simp [advance, step] <;> omega
    simpa only [P, he] using hitTotal_move (a+b,a-b) h (1,3)
  have downJ (a b : ℤ) (h : P a b) : P a (b-1) := by
    have he : advance (a+b,a-b) (3,1) = (a+(b-1),a-(b-1)) := by
      apply Prod.ext <;> simp [advance, step] <;> omega
    simpa only [P, he] using hitTotal_move (a+b,a-b) h (3,1)
  have hzero : P 0 0 := hitTotal_zero
  have hi : P i 0 := Int.induction_on (motive := fun a => P a 0) i hzero
    (fun a h => upI a 0 h) (fun a h => downI (-a) 0 h)
  exact Int.induction_on (motive := fun b => P i b) j hi
    (fun b h => upJ i b h) (fun b h => downJ i (-b) h)

private theorem hitTotal_even (a b : ℤ) (h : (a+b) % 2 = 0) :
    hitTotal (a,b) = 1 := by
  have hi : (a+b)/2 + (a-b)/2 = a := by omega
  have hj : (a+b)/2 - (a-b)/2 = b := by omega
  simpa only [hi, hj] using hitTotal_diagonal ((a+b)/2) ((a-b)/2)

private theorem pgf_quotient (x : Point) (z : ℝ≥0∞) (hz : z < 1) :
    (∑' n, collisionMass x n * z^n) =
      (∑' n, kernel n x * z^n) / (∑' n, kernel n 0 * z^n) := by
  have hpos : 1 ≤ ∑' n, kernel n 0 * z^n := by
    simpa [kernel_zero] using
      (ENNReal.sum_le_tsum (f := fun n => kernel n 0 * z^n) {0})
  have hfin : (∑' n, kernel n 0 * z^n) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (g := fun n => z^n) _)
    · exact (tsum_geometric_lt_top.2 hz).ne
    · intro n
      simpa only [one_mul] using mul_le_mul_left (kernel_le_one n 0) (z^n)
  apply (ENNReal.eq_div_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one hpos)) hfin).2
  rw [mul_comm, cauchy]
  apply tsum_congr
  intro n
  conv_rhs => rw [renewal, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp : z^n = z^j * z^(n-j) := by
    conv_lhs => rw [← Nat.add_sub_of_le h, pow_add]
  rw [← absorb_eq_collision, hp]
  ring
private theorem shiftGap (x : Point) (s : ℕ → Move) (n : ℕ) :
    gap x s (n+1) = gap (advance x (s 0)) (fun k => s (k+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gap, ih]; rfl

private theorem shiftHit (x : Point) (s : ℕ → Move) (n : ℕ) :
    firstHit x s (n+1) ↔ x ≠ 0 ∧
      firstHit (advance x (s 0)) (fun k => s (k+1)) n := by
  unfold firstHit
  rw [shiftGap]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨hp 0 (Nat.zero_lt_succ _), h, ?_⟩
    intro k hk
    rw [← shiftGap]
    exact hp _ (Nat.succ_lt_succ hk)
  · rintro ⟨hx, h, hp⟩
    refine ⟨h, ?_⟩
    rintro (_ | k) hk
    · exact hx
    · rw [shiftGap]
      exact hp k (Nat.lt_of_succ_lt_succ hk)

variable {Ω : Type}

private def event (S : Ω → ℕ → Move) (l : List Move) (x : Point) (n : ℕ) : Set Ω :=
  {ω | history (S ω) l.length = l ∧ firstHit x (fun i => S ω (l.length + i)) n}

private theorem splitEvent (S : Ω → ℕ → Move) (l : List Move) (x : Point)
    (hx : x ≠ 0) (n : ℕ) :
    event S l x (n+1) = ⋃ d : Move, event S (d :: l) (advance x d) n := by
  ext ω
  simp only [event, Set.mem_ofPred_eq, Set.mem_iUnion, List.length_cons, history,
    List.cons.injEq, shiftHit, Nat.add_zero, Nat.succ_add, Nat.add_succ]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨_, ⟨rfl, hl⟩, h.2⟩
  · rintro ⟨d, ⟨rfl, hl⟩, h⟩
    exact ⟨hl, hx, h⟩

private theorem eventLaw [MeasurableSpace Ω] (μ : Measure Ω) (S : Ω → ℕ → Move)
    (hc : ∀ l : List Move, MeasurableSet {ω | history (S ω) l.length = l} ∧
      μ {ω | history (S ω) l.length = l} = ((16 : ℝ≥0∞)⁻¹)^l.length)
    (n : ℕ) (l : List Move) (x : Point) :
    MeasurableSet (event S l x n) ∧
    μ (event S l x n) = ((16 : ℝ≥0∞)⁻¹)^l.length * absorb n x := by
  induction n generalizing l x with
  | zero =>
    by_cases hx : x = 0
    · simpa [event, firstHit, gap, absorb, hx] using hc l
    · simp [event, firstHit, gap, absorb, hx]
  | succ n ih =>
    by_cases hx : x = 0
    · have he : event S l x (n+1) = ∅ := by
        ext ω
        simp [event, shiftHit, hx]
      rw [he]
      simp [absorb, hx]
    rw [splitEvent S l x hx n]
    have hm := fun d : Move => (ih (d :: l) (advance x d)).1
    refine ⟨MeasurableSet.iUnion hm, ?_⟩
    have hd : Pairwise (Function.onFun Disjoint
        (fun d : Move => event S (d :: l) (advance x d) n)) := by
      intro d e hne
      apply Set.disjoint_left.mpr
      intro ω hd he
      exact hne (List.cons.inj (hd.1.symm.trans he.1)).1
    rw [measure_iUnion hd hm, tsum_fintype, absorb, if_neg hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [(ih (d :: l) (advance x d)).2, List.length_cons, pow_succ, mul_assoc]

private theorem gap_parity (x : Point) (s : ℕ → Move) (n : ℕ) :
    ((gap x s n).1 + (gap x s n).2) % 2 = (x.1+x.2) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gap, adv_parity, ih]

end OMA.P_mo_411878_c3

open OMA.P_mo_411878_c3

theorem OMA.solution : type_of% @OMA.S_mo_411878_c3.main := by
  intro a b Ω m μ hμ S hc
  let E := fun n : ℕ => {ω | firstHit (a,b) (S ω) n}
  have law (n : ℕ) : MeasurableSet (E n) ∧ μ (E n) = collisionMass (a,b) n := by
    rw [← absorb_eq_collision]
    simpa [E, event, history] using eventLaw μ S hc n [] (a,b)
  refine ⟨fun n => (law n).2, pgf_quotient (a,b), ?_⟩
  have neverLaw : μ {ω | ∀ n, gap (a,b) (S ω) n ≠ 0} =
      1 - ∑' n, collisionMass (a,b) n := by
    have hd : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro ω hi hj
      rcases lt_or_gt_of_ne hij with h | h
      · exact hj.2 i h hi.1
      · exact hi.2 j h hj.1
    have he : {ω | ∀ n, gap (a,b) (S ω) n ≠ 0} = (⋃ n, E n)ᶜ := by
      ext ω
      rw [Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · rintro h ⟨n, hn⟩
        exact h n hn.1
      · intro h n hn
        have ex : ∃ k, gap (a,b) (S ω) k = 0 := ⟨n, hn⟩
        exact h ⟨Nat.find ex, Nat.find_spec ex, fun _ hk => Nat.find_min ex hk⟩
    have hm := fun n => (law n).1
    rw [he, prob_compl_eq_one_sub (MeasurableSet.iUnion hm), measure_iUnion hd hm]
    exact congrArg (fun t : ℝ≥0∞ => 1 - t) (tsum_congr fun n => (law n).2)
  by_cases h : (a+b) % 2 = 0
  · rw [if_pos h, neverLaw]
    simp_rw [← absorb_eq_collision]
    change 1 - hitTotal (a,b) = 0
    simp [hitTotal_even a b h]
  · rw [if_neg h]
    have he : {ω | ∀ n, gap (a,b) (S ω) n ≠ 0} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω n hn
      apply h
      simpa [hn] using (gap_parity (a,b) (S ω) n).symm
    rw [he, measure_univ]
