import OMAStatements.S_mo_255902_c3

open Matrix MatrixGroups
open scoped commutatorElement

namespace OMA.P_mo_255902_c3

section ElementarySL2

variable {R : Type*} [CommRing R]

private def U (b : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

private def L (c : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

private def D (u : Rˣ) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩

private def W (u : Rˣ) : SpecialLinearGroup (Fin 2) R :=
  U (u : R) * L (-((u⁻¹ : Rˣ) : R)) * U (u : R)

private lemma U_mul (a b : R) : U a * U b = U (a + b) := by
  apply Subtype.ext
  change !![1, a; 0, 1] * !![1, b; 0, 1] = !![1, a + b; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma U_zero : U (0 : R) = 1 := by
  apply Subtype.ext
  change !![1, (0 : R); 0, 1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma U_inv (a : R) : (U a)⁻¹ = U (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [U_mul, add_neg_cancel, U_zero])

private lemma L_mul (a b : R) : L a * L b = L (a + b) := by
  apply Subtype.ext
  change !![1, 0; a, 1] * !![1, 0; b, 1] = !![1, 0; a + b, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma L_zero : L (0 : R) = 1 := by
  apply Subtype.ext
  change !![1, 0; (0 : R), 1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma L_inv (a : R) : (L a)⁻¹ = L (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [L_mul, add_neg_cancel, L_zero])

private lemma D_mul (u v : Rˣ) : D u * D v = D (u * v) := by
  apply Subtype.ext
  change !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] * !![(v : R), 0; 0, ((v⁻¹ : Rˣ) : R)] =
    !![((u * v : Rˣ) : R), 0; 0, (((u * v)⁻¹ : Rˣ) : R)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma D_one : D (1 : Rˣ) = 1 := by
  apply Subtype.ext
  change !![((1 : Rˣ) : R), 0; 0, (((1 : Rˣ)⁻¹ : Rˣ) : R)] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma D_inv (u : Rˣ) : (D u)⁻¹ = D u⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [D_mul, mul_inv_cancel, D_one])

private lemma comm_D_U (u : Rˣ) (x : R) :
    ⁅D u, U x⁆ = U (((u : R) ^ 2 - 1) * x) := by
  rw [commutatorElement_def, D_inv, U_inv]
  apply Subtype.ext
  change !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] * !![1, x; 0, 1] *
      !![((u⁻¹ : Rˣ) : R), 0; 0, (u : R)] * !![1, -x; 0, 1] =
    !![1, ((u : R) ^ 2 - 1) * x; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma comm_D_inv_L (u : Rˣ) (x : R) :
    ⁅D u⁻¹, L x⁆ = L (((u : R) ^ 2 - 1) * x) := by
  rw [commutatorElement_def, D_inv, inv_inv, L_inv]
  apply Subtype.ext
  change !![((u⁻¹ : Rˣ) : R), 0; 0, (u : R)] * !![1, 0; x, 1] *
      !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] * !![1, 0; -x, 1] =
    !![1, 0; ((u : R) ^ 2 - 1) * x, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma W_val (u : Rˣ) :
    (W u : Matrix (Fin 2) (Fin 2) R) = !![0, (u : R); -((u⁻¹ : Rˣ) : R), 0] := by
  change !![1, (u : R); 0, 1] * !![1, 0; -((u⁻¹ : Rˣ) : R), 1] * !![1, (u : R); 0, 1] =
    !![0, (u : R); -((u⁻¹ : Rˣ) : R), 0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma W_mul_W_neg_one (u : Rˣ) : W u * W (-1) = D u := by
  apply Subtype.ext
  change (W u : Matrix (Fin 2) (Fin 2) R) * (W (-1 : Rˣ) : Matrix (Fin 2) (Fin 2) R) =
    !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)]
  rw [W_val, W_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma decomp_of_unit_topLeft (A : SpecialLinearGroup (Fin 2) R)
    (u : Rˣ) (hu : (u : R) = (A : Matrix (Fin 2) (Fin 2) R) 0 0) :
    A = L ((A : Matrix (Fin 2) (Fin 2) R) 1 0 * ((u⁻¹ : Rˣ) : R)) * D u *
      U (((u⁻¹ : Rˣ) : R) * (A : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) R) 0 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.prop
  have hd : (A : Matrix (Fin 2) (Fin 2) R) 1 1 =
      ((u⁻¹ : Rˣ) : R) * (1 + (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0) := by
    have h1 : (u : R) * (A : Matrix (Fin 2) (Fin 2) R) 1 1 =
        1 + (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      rw [hu]
      linear_combination hdet
    calc
      (A : Matrix (Fin 2) (Fin 2) R) 1 1 =
          ((u⁻¹ : Rˣ) : R) * ((u : R) * (A : Matrix (Fin 2) (Fin 2) R) 1 1) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Rˣ) : R) *
          (1 + (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0) := by
        rw [h1]
  apply Subtype.ext
  change (A : Matrix (Fin 2) (Fin 2) R) =
    !![1, 0; (A : Matrix (Fin 2) (Fin 2) R) 1 0 * ((u⁻¹ : Rˣ) : R), 1] *
      !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] *
      !![1, ((u⁻¹ : Rˣ) : R) * (A : Matrix (Fin 2) (Fin 2) R) 0 1; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hd]
    ring

private lemma mem_of_elementary {H : Subgroup (SpecialLinearGroup (Fin 2) R)}
    (hU : ∀ b : R, U b ∈ H) (hL : ∀ c : R, L c ∈ H)
    (A : SpecialLinearGroup (Fin 2) R)
    (hunit : IsUnit ((A : Matrix (Fin 2) (Fin 2) R) 0 0) ∨
      IsUnit ((A : Matrix (Fin 2) (Fin 2) R) 1 0)) : A ∈ H := by
  have hW : ∀ u : Rˣ, W u ∈ H := fun u =>
    H.mul_mem (H.mul_mem (hU _) (hL _)) (hU _)
  have hD : ∀ u : Rˣ, D u ∈ H := fun u => by
    rw [← W_mul_W_neg_one u]
    exact H.mul_mem (hW u) (hW (-1))
  have hTop : ∀ B : SpecialLinearGroup (Fin 2) R,
      IsUnit ((B : Matrix (Fin 2) (Fin 2) R) 0 0) → B ∈ H := by
    rintro B ⟨u, hu⟩
    rw [decomp_of_unit_topLeft B u hu]
    exact H.mul_mem (H.mul_mem (hL _) (hD u)) (hU _)
  rcases hunit with h0 | h1
  · exact hTop A h0
  · have hWA0 : ((W (1 : Rˣ) * A : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 =
        (A : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      change ((W (1 : Rˣ) : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R)) 0 0 =
        (A : Matrix (Fin 2) (Fin 2) R) 1 0
      rw [W_val]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hWA : W (1 : Rˣ) * A ∈ H := hTop (W 1 * A) (by rwa [hWA0])
    have hA : A = (W (1 : Rˣ))⁻¹ * (W (1 : Rˣ) * A) := by simp
    rw [hA]
    exact H.mul_mem (H.inv_mem (hW 1)) hWA

end ElementarySL2

private lemma sl2_zmod_pow_commutator_eq_top {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {k : ℕ} (hk : 1 ≤ k) :
    commutator (SpecialLinearGroup (Fin 2) (ZMod (p ^ k))) = ⊤ := by
  have hp_prime : p.Prime := Fact.out
  have hcop2 : Nat.Coprime 2 (p ^ k) :=
    ((hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right k
  have hcop3 : Nat.Coprime 3 (p ^ k) :=
    ((hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp)).symm).pow_right k
  have h2u : IsUnit (2 : ZMod (p ^ k)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hcop2
  have h3u : IsUnit (3 : ZMod (p ^ k)) := by
    simpa using (ZMod.isUnit_iff_coprime 3 (p ^ k)).mpr hcop3
  obtain ⟨u2, hu2⟩ := h2u
  obtain ⟨u3, hu3⟩ := h3u
  have hsq : (u2 : ZMod (p ^ k)) ^ 2 - 1 = (u3 : ZMod (p ^ k)) := by
    rw [hu2, hu3]
    norm_num
  have hU : ∀ b : ZMod (p ^ k), U b ∈ commutator (SpecialLinearGroup (Fin 2) (ZMod (p ^ k))) := by
    intro b
    have heq : U b = ⁅D u2, U (((u3⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * b)⁆ := by
      rw [comm_D_U, hsq, ← mul_assoc, Units.mul_inv, one_mul]
    rw [heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hL : ∀ c : ZMod (p ^ k), L c ∈ commutator (SpecialLinearGroup (Fin 2) (ZMod (p ^ k))) := by
    intro c
    have heq : L c = ⁅D u2⁻¹, L (((u3⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * c)⁆ := by
      rw [comm_D_inv_L, hsq, ← mul_assoc, Units.mul_inv, one_mul]
    rw [heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [eq_top_iff]
  intro A _
  apply mem_of_elementary hU hL A
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨h0, h1⟩
  have hne : k ≠ 0 := by omega
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hne) (ZMod p)
  have hzero : ∀ x : ZMod (p ^ k), ¬ IsUnit x → π x = 0 := by
    intro x hx
    have hnc : ¬ Nat.Coprime x.val (p ^ k) := by
      intro hc
      apply hx
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.isUnit_iff_coprime x.val (p ^ k)).mpr hc
    have hncp : ¬ Nat.Coprime x.val p := fun hc => hnc (hc.pow_right k)
    have hdvd : p ∣ x.val := by
      by_contra hnd
      exact hncp (hp_prime.coprime_iff_not_dvd.mpr hnd).symm
    have hcast : π x = (x.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast π x.val
    rw [hcast]
    exact (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd
  have h0' : π ((A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0) = 0 := hzero _ h0
  have h1' : π ((A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0) = 0 := hzero _ h1
  have hdet : (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 *
      (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1 *
      (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.prop
  have hbad := congrArg π hdet
  simp [map_sub, map_mul, map_one, h0', h1'] at hbad

private lemma reduceGL_toGL (p n : ℕ) (A : SpecialLinearGroup (Fin 2) (ZMod (p ^ n))) :
    OMA.S_mo_255902_c3.reduceGL p n (SpecialLinearGroup.toGL A) =
      SpecialLinearGroup.toGL (OMA.S_mo_255902_c3.reduceSL p n A) := by
  apply Units.ext
  rfl

private lemma congruenceKernel_eq (p n : ℕ) :
    OMA.S_mo_255902_c3.congruenceKernel p n =
      OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ n)) ⊓ (OMA.S_mo_255902_c3.reduceGL p n).ker := by
  ext x
  simp only [OMA.S_mo_255902_c3.congruenceKernel, OMA.S_mo_255902_c3.slSubgroup,
    Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.mem_inf, MonoidHom.mem_range]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨⟨A, rfl⟩, ?_⟩
    rw [reduceGL_toGL, hA, map_one]
  · rintro ⟨⟨A, rfl⟩, hx⟩
    refine ⟨A, ?_, rfl⟩
    rw [reduceGL_toGL] at hx
    apply Subtype.ext
    exact congrArg Units.val hx

private lemma commutator_le_slSubgroup {R : Type*} [CommRing R]
    (G : Subgroup (GL (Fin 2) R)) :
    (⁅G, G⁆ : Subgroup (GL (Fin 2) R)) ≤ OMA.S_mo_255902_c3.slSubgroup R := by
  refine Subgroup.commutator_le.mpr fun x _ y _ => ?_
  have hdet : GeneralLinearGroup.det (⁅x, y⁆ : GL (Fin 2) R) = 1 := by
    rw [map_commutatorElement, commutatorElement_def,
      mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  refine ⟨⟨(⁅x, y⁆ : GL (Fin 2) R).val, congrArg Units.val hdet⟩, ?_⟩
  exact Units.ext rfl

private lemma induction_step {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (n : ℕ) (hn : 2 ≤ n) (G_n : Subgroup (GL (Fin 2) (ZMod (p ^ n))))
    (hIH : OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ (n - 1))) ≤
      G_n.map (OMA.S_mo_255902_c3.reduceGL p n)) :
    (G_n ⊓ OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ n))).map (OMA.S_mo_255902_c3.reduceGL p n) =
      G_n.map (OMA.S_mo_255902_c3.reduceGL p n) ⊓
        OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ (n - 1))) ∧
    (OMA.S_mo_255902_c3.congruenceKernel p n ≤ G_n →
      OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ n)) ≤ G_n) := by
  let f := OMA.S_mo_255902_c3.reduceGL p n
  let S_n := OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ n))
  let S_prev := OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ (n - 1)))
  have hmapS : S_n.map f ≤ S_prev := by
    rintro y ⟨x, ⟨A, rfl⟩, rfl⟩
    exact ⟨OMA.S_mo_255902_c3.reduceSL p n A, (reduceGL_toGL p n A).symm⟩
  have hperf : ⁅S_prev, S_prev⁆ = S_prev := by
    let i := SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod (p ^ (n - 1)))
    have h := congrArg (Subgroup.map i) (sl2_zmod_pow_commutator_eq_top hp (k := n - 1) (by omega))
    rwa [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map] at h
  have hsurj : (G_n ⊓ S_n).map f = G_n.map f ⊓ S_prev := by
    apply le_antisymm
    · exact le_inf (Subgroup.map_mono inf_le_left) ((Subgroup.map_mono inf_le_right).trans hmapS)
    · refine inf_le_right.trans ?_
      have h1 : S_prev ≤ (⁅G_n, G_n⁆ : Subgroup _).map f :=
        hperf.ge.trans (Subgroup.commutator_le_map_commutator hIH hIH)
      have h2 : (⁅G_n, G_n⁆ : Subgroup _) ≤ G_n ⊓ S_n :=
        le_inf G_n.commutator_le_self (commutator_le_slSubgroup G_n)
      exact h1.trans (Subgroup.map_mono h2)
  refine ⟨hsurj, ?_⟩
  intro hH x hxS
  have hfx : f x ∈ G_n.map f ⊓ S_prev :=
    ⟨hIH (hmapS ⟨x, hxS, rfl⟩), hmapS ⟨x, hxS, rfl⟩⟩
  rw [← hsurj] at hfx
  obtain ⟨g, ⟨hgG, hgS⟩, hfg⟩ := hfx
  have hxg_ker : x * g⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hfg, mul_inv_cancel]
  have hxg_H : x * g⁻¹ ∈ OMA.S_mo_255902_c3.congruenceKernel p n := by
    rw [congruenceKernel_eq]
    exact ⟨S_n.mul_mem hxS (S_n.inv_mem hgS), hxg_ker⟩
  have hxg_G : x * g⁻¹ ∈ G_n := hH hxg_H
  have hxeq : x = (x * g⁻¹) * g := by simp
  rw [hxeq]
  exact G_n.mul_mem hxg_G hgG

private lemma modPowImage_map_reduceGL {p : ℕ} [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) ℤ_[p])) (n : ℕ) :
    (OMA.S_mo_255902_c3.modPowImage p G n).map (OMA.S_mo_255902_c3.reduceGL p n) =
      OMA.S_mo_255902_c3.modPowImage p G (n - 1) := by
  unfold OMA.S_mo_255902_c3.modPowImage OMA.S_mo_255902_c3.reduceGL
  rw [Subgroup.map_map, ← GeneralLinearGroup.map_comp,
    PadicInt.zmod_cast_comp_toZModPow (n - 1) n (Nat.sub_le n 1)]

end OMA.P_mo_255902_c3

open OMA.P_mo_255902_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_255902_c3.main := by
  intro p inst hp
  refine ⟨fun n hn G_n hIH => induction_step hp n hn G_n hIH, ?_⟩
  intro G h1 hH
  have hall : ∀ n : ℕ, 1 ≤ n →
      OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ n)) ≤ OMA.S_mo_255902_c3.modPowImage p G n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      by_cases hm : m = 0
      · subst hm
        exact h1
      · have hprev : OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ (m + 1 - 1))) ≤
            (OMA.S_mo_255902_c3.modPowImage p G (m + 1)).map
              (OMA.S_mo_255902_c3.reduceGL p (m + 1)) := by
          rw [modPowImage_map_reduceGL]
          exact ih (by omega)
        exact (induction_step hp (m + 1) (by omega) _ hprev).2 (hH (m + 1) (by omega))
  refine ⟨hall, ?_⟩
  intro n hn
  have hprev : OMA.S_mo_255902_c3.slSubgroup (ZMod (p ^ (n - 1))) ≤
      (OMA.S_mo_255902_c3.modPowImage p G n).map (OMA.S_mo_255902_c3.reduceGL p n) := by
    rw [modPowImage_map_reduceGL]
    exact hall (n - 1) (by omega)
  simpa [modPowImage_map_reduceGL] using (induction_step hp n hn _ hprev).1
