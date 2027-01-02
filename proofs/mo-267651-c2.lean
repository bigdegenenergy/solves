import OMAStatements.S_mo_267651_c2

open OMA.S_mo_267651_c2 Polynomial

private theorem finite_eval_zero (P : Polynomial ℤ) (hP : P ≠ 0) :
    {n : ℕ | P.eval (n : ℤ) = 0}.Finite := by
  have h : {x : ℤ | P.eval x = 0}.Finite := by
    exact finite_setOfPred_isRoot hP
  exact h.preimage (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective).injOn

private theorem classify (S : Set ℕ) (hS : S ⊆ {p : ℕ | p.Prime})
    (hi : S.Infinite) (hs : SparseClasses S) (P : Polynomial ℤ)
    (hd : 0 < P.natDegree)
    (hp : ∀ p ∈ S, ∃ q : ℕ, q.Prime ∧ P.eval (p : ℤ) = (q : ℤ)) :
    P = X := by
  by_contra hx
  have hf : {n : ℕ | P.eval (n : ℤ) = (n : ℤ)}.Finite := by
    simpa [eval_sub, sub_eq_zero] using finite_eval_zero (P - X) (sub_ne_zero.mpr hx)
  have hv (q : ℕ) : {n : ℕ | P.eval (n : ℤ) = (q : ℤ)}.Finite := by
    have hne : P - C (q : ℤ) ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      rw [he, natDegree_C] at hd
      exact (Nat.lt_irrefl _ hd)
    simpa [eval_sub, sub_eq_zero] using finite_eval_zero (P - C (q : ℤ)) hne
  obtain ⟨p, hps, hpf⟩ := (hi.diff hf).nonempty
  obtain ⟨q, hq, hpq⟩ := hp p hps
  obtain ⟨r, hrs, hrf⟩ := (hi.diff (hf.union (hv q))).nonempty
  obtain ⟨t, ht, hrt⟩ := hp r hrs
  have hpne : p ≠ q := by
    intro h
    exact hpf (hpq.trans (by rw [h]))
  have hrne : r ≠ t := by
    intro h
    exact (fun hh => hrf (Or.inl hh)) (hrt.trans (by rw [h]))
  have hqt : q ≠ t := by
    intro h
    exact hrf (Or.inr (hrt.trans (by rw [h])))
  have sparse (p q : ℕ) (hq : q.Prime) (he : P.eval (p : ℤ) = (q : ℤ))
      (m : ℕ) [NeZero m] (hm : q ∣ m) (a : ZMod m)
      (ha : ZMod.castHom hm (ZMod q) a = (p : ZMod q)) :
      {n ∈ S | (n : ZMod m) = a}.Finite := by
    apply (hv q).subset
    intro n hn
    have hn' : (n : ZMod q) = (p : ZMod q) := by
      rw [← ha, ← hn.2, map_natCast]
    obtain ⟨u, hu, heu⟩ := hp n hn.1
    have hmap (k : ℕ) :
        ((P.eval (k : ℤ) : ℤ) : ZMod q) = P.eval₂ (Int.castRingHom (ZMod q)) (k : ZMod q) := by
      have h := eval₂_at_apply (p := P) (Int.castRingHom (ZMod q)) (k : ℤ)
      rw [map_natCast] at h
      exact h.symm
    have hz : (u : ZMod q) = 0 := by
      rw [← Int.cast_natCast, ← heu, hmap, hn', ← hmap, he, Int.cast_natCast]
      exact ZMod.natCast_self q
    have hdiv : q ∣ u := (ZMod.natCast_eq_zero_iff u q).mp hz
    exact heu.trans (by rw [(Nat.prime_dvd_prime_iff_eq hq hu).mp hdiv])
  have hcop : q.Coprime t := (Nat.coprime_primes hq ht).mpr hqt
  letI : NeZero (q * t) := ⟨Nat.mul_ne_zero hq.ne_zero ht.ne_zero⟩
  let e := ZMod.chineseRemainder hcop
  have e1 (a : ZMod (q * t)) :
      (e a).1 = ZMod.castHom (dvd_mul_right q t) (ZMod q) a := by
    exact RingHom.congr_fun (RingHom.ext_zmod
      ((RingHom.fst (ZMod q) (ZMod t)).comp e.toRingHom) _) a
  have e2 (a : ZMod (q * t)) :
      (e a).2 = ZMod.castHom (dvd_mul_left t q) (ZMod t) a := by
    exact RingHom.congr_fun (RingHom.ext_zmod
      ((RingHom.snd (ZMod q) (ZMod t)).comp e.toRingHom) _) a
  have up : IsUnit (p : ZMod q) := by
    have hpp : p.Prime := hS hps
    exact (ZMod.isUnit_iff_coprime p q).mpr ((Nat.coprime_primes hpp hq).mpr hpne)
  have ur : IsUnit (r : ZMod t) := by
    have hrp : r.Prime := hS hrs
    exact (ZMod.isUnit_iff_coprime r t).mpr ((Nat.coprime_primes hrp ht).mpr hrne)
  have unit (a : ZMod q) (b : ZMod t) (ha : IsUnit a) (hb : IsUnit b) :
      IsUnit (e.symm (a,b)) := by
    exact (Prod.isUnit_iff.mpr ⟨ha, hb⟩ : IsUnit (a,b)).map e.symm.toRingHom
  obtain ⟨χ, hχ, hc⟩ := hs (q*t) ⟨e.symm (p,r), unit _ _ up ur,
    sparse p q hq hpq _ (dvd_mul_right q t) _ (by rw [← e1, e.apply_symm_apply])⟩
  have row (b : ZMod t) (hb : IsUnit b) : χ (e.symm (p,b)) = 1 :=
    hc _ (unit _ _ up hb)
      (sparse p q hq hpq _ (dvd_mul_right q t) _ (by rw [← e1, e.apply_symm_apply]))
  have col (a : ZMod q) (ha : IsUnit a) : χ (e.symm (a,r)) = 1 :=
    hc _ (unit _ _ ha ur)
      (sparse r t ht hrt _ (dvd_mul_left t q) _ (by rw [← e2, e.apply_symm_apply]))
  apply hχ
  apply MulChar.ext
  intro x
  have hu := Prod.isUnit_iff.mp (x.isUnit.map e.toRingHom)
  have he : e.symm (p,(e x).2) * e.symm ((e x).1,r) = e.symm (p,r) * x := by
    apply e.injective
    simp only [map_mul, e.apply_symm_apply]
    exact Prod.ext rfl (mul_comm _ _)
  have hh := congrArg χ he
  have hb : IsUnit (e x).2 := hu.2
  have ha : IsUnit (e x).1 := hu.1
  simp only [map_mul, row _ hb, col _ ha, row _ ur, one_mul] at hh
  rw [MulChar.one_apply_coe]
  exact hh.symm

private theorem sparse_primes : SparseClasses {p : ℕ | p.Prime} := by
  intro m hm h
  obtain ⟨a, ha, hf⟩ := h
  exfalso
  apply hf.not_infinite
  exact Nat.infinite_setOfPred_prime_and_eq_mod ha

theorem OMA.solution : type_of% @OMA.S_mo_267651_c2.main := by
  refine ⟨?_, sparse_primes, classify⟩
  intro P hd hp
  exact classify _ (fun _ h => h) Nat.infinite_setOf_prime sparse_primes P hd hp
