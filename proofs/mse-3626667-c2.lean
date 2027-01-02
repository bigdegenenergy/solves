import OMAStatements.S_mse_3626667_c2

open OMA.S_mse_3626667_c2
open ArithmeticFunction

namespace OMA.P_mse_3626667_c2

lemma le_sigma (m : ℕ) (hm : m ≠ 0) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩)

end OMA.P_mse_3626667_c2

open OMA.P_mse_3626667_c2

theorem OMA.solution : type_of% @OMA.S_mse_3626667_c2.main := by
  intro q k n hq hq4 _ hqn hn hperfect hg hk
  subst k
  simp only [pow_one] at hperfect hg
  let M := n ^ 2
  change Nat.Perfect (q * M) at hperfect
  change Nat.gcd (sigma 1 q) (sigma 1 M) = Nat.gcd M (sigma 1 M) at hg
  have hM : M ≠ 0 := pow_ne_zero _ (by have := hn.pos; omega)
  have hodd : Odd M := hn.pow
  have hsigq : sigma 1 q = q + 1 := by
    simpa only [pow_one, Nat.reduceAdd, geom_sum_two] using sigma_one_apply_prime_pow (i := 1) hq
  have hperf : (q + 1) * sigma 1 M = 2 * (q * M) := by
    rw [← hsigq, ← isMultiplicative_sigma.map_mul_of_coprime (hqn.pow_right 2),
      sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperfect.2).mp hperfect
  have hqnd : ¬q ∣ q + 1 := by
    intro h
    have h1 : q ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl q)
    exact hq.not_dvd_one h1
  have hqd : q ∣ sigma 1 M := by
    apply (hq.dvd_mul.mp _).resolve_left hqnd
    rw [hperf, ← mul_assoc, mul_comm 2 q, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨d, hd⟩ := hqd
  let A := q / 2 + 1
  have hA : q + 1 = 2 * A := by dsimp [A]; omega
  have hMd : M = A * d := by
    rw [hd, hA] at hperf
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hq.pos)
    nlinarith only [hperf]
  have hdM : d ∣ M := hMd ▸ dvd_mul_left d A
  have hdS : d ∣ sigma 1 M := hd ▸ dvd_mul_left d q
  have hdq : d ∣ q + 1 := by
    rw [← hsigq]
    exact (Nat.dvd_gcd hdM hdS).trans (hg ▸ Nat.gcd_dvd_left (sigma 1 q) (sigma 1 M))
  have hd2 : Nat.Coprime d 2 := hodd.coprime_two_right.of_dvd_left hdM
  have hdA : d ∣ A := hd2.dvd_mul_left.mp (hA ▸ hdq)
  have hprod : sigma 1 M = ∏ p ∈ M.primeFactors, sigma 1 (p ^ M.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hM,
      Nat.prod_factorization_eq_prod_primeFactors]
  have hqd' : q ∣ sigma 1 M := hd ▸ dvd_mul_right q d
  rw [hprod] at hqd'
  obtain ⟨p, hpM, u, hu⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp hqd'
  have hp := Nat.prime_of_mem_primeFactors hpM
  have hpdiv : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
  let P := ordProj[p] M
  let m := ordCompl[p] M
  let s := sigma 1 m
  let t := p - 1
  change sigma 1 P = q * u at hu
  have hP : 0 < P := Nat.ordProj_pos M p
  have hm : 0 < m := Nat.ordCompl_pos p hM
  have hPm : P * m = M := Nat.ordProj_mul_ordCompl_eq_self M p
  have hpdP : p ∣ P := Nat.dvd_ordProj_of_dvd hM hp hpdiv
  have hpc : Nat.Coprime P m := (Nat.coprime_ordCompl hp hM).pow_left _
  have hds : d = u * s := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [← hd, ← hPm, isMultiplicative_sigma.map_mul_of_coprime hpc, hu, mul_assoc]
  have hu0 : 0 < u := by
    have h := sigma_pos 1 P hP.ne'
    rw [hu] at h
    exact Nat.pos_of_mul_pos_left h
  have hms : m ≤ s := le_sigma m hm.ne'
  have hs : 0 < s := hm.trans_le hms
  have ht : t + 1 = p := by dsimp [t]; have := hp.two_le; omega
  have hgeom : q * u * t + 1 = p * P := by
    rw [← hu]
    dsimp only [P]
    rw [sigma_one_apply_prime_pow hp, ← pow_succ']
    simpa only [ht] using geom_sum_mul_add t (M.factorization p + 1)
  have hpA : p ∣ A := by
    have h : p ∣ A * d := hMd ▸ hpdiv
    exact (hp.dvd_mul.mp h).elim id (fun h => h.trans hdA)
  have huLarge : t ≤ u := by
    have he : (q + 1) * u * t + (u + 1) = p * P + p * u := by
      linear_combination hgeom + u * ht
    have hleft : p ∣ (q + 1) * u * t := by
      rw [hA]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpA 2) u) t
    have hright : p ∣ p * P + p * u := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hadd : p ∣ (q + 1) * u * t + (u + 1) := by rw [he]; exact hright
    have hud : p ∣ u + 1 := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hadd hleft
    have hbound := Nat.le_of_dvd (Nat.succ_pos u) hud
    omega
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    have hn2 : ¬ 2 ∣ M := by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hodd
    by_contra! hlt
    have : p = 2 := by omega
    exact hn2 (this ▸ hpdiv)
  have htu : 1 < t * u := by
    calc
      1 < t := by omega
      _ = t * 1 := (mul_one _).symm
      _ ≤ t * u := Nat.mul_le_mul_left _ hu0
  have he : P * (2 * m * t) + s = P * (p * s) + s * (t * u) := by
    have hqA : (q + 1) * (u * s) = 2 * (P * m) := by rw [← hds, hA, mul_assoc, ← hMd, hPm]
    linear_combination s * hgeom - t * hqA
  have hdif : P ∣ s * (t * u) - s := by
    have he' : s * (t * u) - s = P * (2 * m * t) - P * (p * s) := by omega
    rw [he']
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hlt : s < s * (t * u) := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left htu hs
  have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdif
  have hPS : P < s * (t * u) := by omega
  have hcontra : M < d * d := by
    rw [← hPm, hds]
    calc
      P * m < (s * (t * u)) * m := Nat.mul_lt_mul_of_pos_right hPS hm
      _ ≤ (s * (u * u)) * s :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ huLarge)) hms
      _ = (u * s) * (u * s) := by ring
  have hle : d * d ≤ M := by
    rw [hMd]
    exact Nat.mul_le_mul_right d (Nat.le_of_dvd (by dsimp [A]; omega) hdA)
  exact (not_lt_of_ge hle) hcontra
