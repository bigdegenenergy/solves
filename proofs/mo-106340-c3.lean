import OMAStatements.S_mo_106340_c3

/-!
Proof of `OMA.S_mo_106340_c3.main`.

The proof of Part 1 (bounded-height enumeration and computable exact minimizer) adapts the
left-inverse lattice-membership argument of `mo-106340` and `mo-106340-c2` to the computable
list enumeration `candidateList` and fold `minHeightVector`. Parts 2 and 3 prove the
deterministic 3-SAT reduction (`satBasis`) and the full-rank dimension-2 factoring barrier
(`factorBasis`).
-/

namespace OMA.P_mo_106340_c3

open Matrix
open scoped BigOperators
open OMA.S_mo_106340_c3

/-! Part 1: Exact computable algorithm -/

lemma mem_boundedRationalsList (H : ℕ) (q : ℚ) (hq : max q.num.natAbs q.den ≤ H) :
    q ∈ boundedRationalsList H := by
  have ha : |q.num| ≤ (H : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_max_left _ _).trans hq
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  let a := (q.num + (H : ℤ)).toNat
  let d := q.den - 1
  have hpos := q.den_pos
  have hden : q.den ≤ H := (le_max_right _ _).trans hq
  have ha' : (a : ℤ) = q.num + H := Int.toNat_of_nonneg (by omega)
  have hda : d + 1 = q.den := by omega
  have ha_lt : a < 2 * H + 1 := by omega
  have hd_lt : d < H := by omega
  unfold boundedRationalsList
  rw [List.mem_flatMap]
  refine ⟨(a : ℚ), by simp; omega, ?_⟩
  rw [List.mem_map]
  refine ⟨(d : ℚ), by simp [hd_lt], ?_⟩
  have hqnum : ((a : ℚ) - H) = q.num := by
    exact_mod_cast (show (a : ℤ) - H = q.num by omega)
  change ((a : ℚ) - H) / ((d : ℚ) + 1) = q
  rw [hqnum, ← Nat.cast_one (R := ℚ), ← Nat.cast_add, hda]
  exact Rat.num_div_den q

lemma mem_allVectors : ∀ (n : ℕ) (qs : List ℚ) (v : Fin n → ℚ),
    (∀ i, v i ∈ qs) → v ∈ allVectors n qs
  | 0, qs, v, _ => by
      have hv : v = Fin.elim0 := by
        ext i
        exact Fin.elim0 i
      simp [allVectors, hv]
  | n + 1, qs, v, hv => by
      unfold allVectors
      rw [List.mem_flatMap]
      refine ⟨v 0, hv 0, ?_⟩
      rw [List.mem_map]
      refine ⟨Fin.tail v, mem_allVectors n qs (Fin.tail v) (fun i => hv i.succ), ?_⟩
      exact Fin.cons_self_tail v

lemma foldl_minHeight {n : ℕ} (l : List (Fin n → ℚ)) (init : Fin n → ℚ) :
    let res := l.foldl (fun best v => if height v < height best then v else best) init
    (res = init ∨ res ∈ l) ∧ height res ≤ height init ∧ ∀ v ∈ l, height res ≤ height v := by
  induction l generalizing init with
  | nil =>
      exact ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | cons a tl ih =>
      dsimp only [List.foldl]
      let init' := if height a < height init then a else init
      obtain ⟨hmem, hle_init', hle_tl⟩ := ih init'
      have hinit'_le_init : height init' ≤ height init := by
        dsimp only [init']
        split_ifs <;> omega
      have hinit'_le_a : height init' ≤ height a := by
        dsimp only [init']
        split_ifs <;> omega
      refine ⟨?_, hle_init'.trans hinit'_le_init, ?_⟩
      · rcases hmem with h1 | h2
        · by_cases hlt : height a < height init
          · simp only [init', if_pos hlt] at h1 ⊢
            exact Or.inr (by simp [h1])
          · simp only [init', if_neg hlt] at h1 ⊢
            exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem a h2)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | htl
        · exact hle_init'.trans hinit'_le_a
        · exact hle_tl v htl

lemma part1 :
    ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ),
      Function.Injective B.mulVec →
        minHeightVector B ∈ minHeightVectors B ∧
        ∀ v, v ∈ minHeightVectors B ↔
          v ≠ 0 ∧ inLattice B v ∧
            ∀ w, w ≠ 0 → inLattice B w → height v ≤ height w := by
  intro n r B hB
  let G := Bᵀ * B
  let C := coordinateMap B
  let b := B *ᵥ Pi.single 0 1
  let H := height b
  have hd : G.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hvG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hh : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
      change (G *ᵥ v) ⬝ᵥ v = 0
      rw [hvG, zero_dotProduct]
    exact hv (hB (by simpa using dotProduct_self_eq_zero.mp hh))
  have hC : C * B = 1 := by
    change ((G.det⁻¹ • G.adjugate) * Bᵀ) * B = 1
    rw [Matrix.mul_assoc]
    change (G.det⁻¹ • G.adjugate) * G = 1
    rw [smul_mul_assoc, adjugate_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hCB (u : Fin (r + 1) → ℚ) : C *ᵥ (B *ᵥ u) = u := by
    rw [mulVec_mulVec, hC, one_mulVec]
  have hlat (v : Fin n → ℚ) :
      (B *ᵥ (C *ᵥ v) = v ∧ ∀ i, ((C *ᵥ v) i).den = 1) ↔ inLattice B v := by
    constructor
    · rintro ⟨hv, hi⟩
      simp only [Rat.den_eq_one_iff] at hi
      exact ⟨fun i => ((C *ᵥ v) i).num, by simpa only [hi] using hv⟩
    · rintro ⟨z, rfl⟩
      rw [hCB]
      exact ⟨rfl, fun i => Rat.den_intCast _⟩
  have hcover (v : Fin n → ℚ) (hh : height v ≤ H) :
      v ∈ allVectors n (boundedRationalsList H) := by
    refine mem_allVectors n (boundedRationalsList H) v fun i => ?_
    refine mem_boundedRationalsList H (v i) ?_
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hh
  have hb0 : b ≠ 0 := by
    simpa [b] using hB.ne (show (Pi.single (0 : Fin (r + 1)) (1 : ℚ)) ≠ 0 by simp)
  have hbL : inLattice B b := by
    refine ⟨Pi.single 0 1, ?_⟩
    congr 1
    ext i
    simp [Pi.single_apply, apply_ite]
  have fromCandidate {v : Fin n → ℚ} (hv : v ∈ candidateList B) : v ≠ 0 ∧ inLattice B v := by
    rw [candidateList, List.mem_filter] at hv
    have hpred := of_decide_eq_true hv.2
    exact ⟨hpred.1, (hlat v).mp ⟨hpred.2.1, hpred.2.2⟩⟩
  have toCandidate {v : Fin n → ℚ} (hh : height v ≤ H) (hv0 : v ≠ 0)
      (hvL : inLattice B v) : v ∈ candidateList B := by
    rw [candidateList, List.mem_filter]
    have hl := (hlat v).mpr hvL
    exact ⟨hcover v hh, decide_eq_true ⟨hv0, hl.1, hl.2⟩⟩
  have hb : b ∈ candidateList B := toCandidate le_rfl hb0 hbL
  obtain ⟨hm_or, hm_le_b, hm_le_all⟩ := foldl_minHeight (candidateList B) b
  have hm_mem : minHeightVector B ∈ candidateList B := by
    unfold minHeightVector
    rcases hm_or with h1 | h2
    · exact h1 ▸ hb
    · exact h2
  obtain ⟨hm0, hmL⟩ := fromCandidate hm_mem
  have hm_min : ∀ w, w ≠ 0 → inLattice B w → height (minHeightVector B) ≤ height w := by
    intro w hw0 hwL
    by_cases hw : height w ≤ H
    · exact hm_le_all w (toCandidate hw hw0 hwL)
    · exact hm_le_b.trans (le_of_not_ge hw)
  refine ⟨?_, ?_⟩
  · unfold minHeightVectors
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨hm_mem, rfl⟩
  · intro v
    unfold minHeightVectors
    rw [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hv, he⟩
      obtain ⟨hv0, hvL⟩ := fromCandidate hv
      exact ⟨hv0, hvL, fun w hw0 hwL => he ▸ hm_min w hw0 hwL⟩
    · rintro ⟨hv0, hvL, hle⟩
      have hv := toCandidate (hle b hb0 hbL) hv0 hvL
      exact ⟨hv, le_antisymm (hle (minHeightVector B) hm0 hmL) (hm_le_all v hv)⟩

/-! Part 2: Strong NP-hardness via deterministic 3-SAT reduction -/

lemma height_ge_dim {n : ℕ} (v : Fin n → ℚ) : n ≤ height v := by
  have h : ∑ _i : Fin n, (1 : ℕ) ≤ ∑ i : Fin n, max (v i).num.natAbs (v i).den := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_trans (v i).den_pos (le_max_right _ _)
  simpa [height] using h

lemma height_eq_dim_iff {n : ℕ} (v : Fin n → ℚ) :
    height v = n ↔ ∀ i, (v i).den = 1 ∧ (v i).num.natAbs ≤ 1 := by
  constructor
  · intro hv
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (1 : ℕ) ≤ max (v i).num.natAbs (v i).den :=
      fun i _ => le_trans (v i).den_pos (le_max_right _ _)
    have hsum : ∑ i : Fin n, (1 : ℕ) = ∑ i : Fin n, max (v i).num.natAbs (v i).den := by
      simpa [height] using hv.symm
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
    intro i
    have hi := heq i (Finset.mem_univ i)
    have hpos := (v i).den_pos
    have h1 : (v i).num.natAbs ≤ 1 := (le_max_left _ _).trans hi.symm.le
    have h2 : (v i).den ≤ 1 := (le_max_right _ _).trans hi.symm.le
    exact ⟨by omega, h1⟩
  · intro h
    unfold height
    have : ∀ i : Fin n, max (v i).num.natAbs (v i).den = 1 := by
      intro i
      obtain ⟨hd, hn⟩ := h i
      omega
    simp [this]

lemma satBasis_mulVec_zero {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool)
    (z : Fin (1 + m + c) → ℚ) :
    (satBasis Φ *ᵥ z) ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, satBasis, ↓reduceIte]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 + m + c))]
  · simp
  · intro s _ hs
    have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    simp [hs0]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma satBasis_mulVec_var {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool)
    (z : Fin (1 + m + c) → ℚ) (r : Fin (1 + m + c)) (hr0 : r.val ≠ 0) (hrm : r.val < 1 + m) :
    (satBasis Φ *ᵥ z) r = 2 * z r - z ⟨0, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, satBasis, hr0, hrm, ↓reduceIte, ↓reduceDIte]
  have hne : (⟨0, by omega⟩ : Fin (1 + m + c)) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
  rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (1 + m + c)) r hne]
  · simp [hr0]
    ring
  · rintro s _ ⟨hs0, hsr⟩
    have h1 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
    have h2 : s.val ≠ r.val := fun h => hsr (Fin.ext h)
    simp [h1, h2]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma satBasis_mulVec_clause {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool)
    (z : Fin (1 + m + c) → ℚ) (r : Fin (1 + m + c)) (hrm : ¬ r.val < 1 + m) :
    let k : Fin c := ⟨r.val - (1 + m), by have := r.isLt; omega⟩
    (satBasis Φ *ᵥ z) r =
      (∑ j : Fin 3,
        if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by omega⟩
        else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by omega⟩) -
      2 * z ⟨0, by omega⟩ + 4 * z r := by
  intro k
  have hr0 : r.val ≠ 0 := by omega
  have hterm : ∀ s : Fin (1 + m + c),
      satBasis Φ r s * z s =
        (if s = ⟨0, by omega⟩ then
            (-2 + ∑ j : Fin 3, if (Φ k j).2 then (0 : ℚ) else 1) * z s
          else 0) +
        (∑ j : Fin 3,
          if s = ⟨(Φ k j).1.val + 1, by omega⟩ then
            (if (Φ k j).2 then (1 : ℚ) else -1) * z s
          else 0) +
        (if s = r then 4 * z s else 0) := by
    intro s
    by_cases hs0 : s.val = 0
    · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
      have hs_ne_r : s ≠ r := fun h => hr0 (hs0 ▸ congrArg Fin.val h).symm
      have hs_ne_lit : ∀ j : Fin 3, s ≠ ⟨(Φ k j).1.val + 1, by omega⟩ := by
        intro j h
        have := congrArg Fin.val h
        simp only [hs0] at this
        omega
      simp only [satBasis, hr0, hrm, hs0, hs_ne_r, hs_ne_lit, ↓reduceIte, ↓reduceDIte,
        add_zero, Finset.sum_const_zero, k]
      rw [if_pos hs_eq]
    · by_cases hsm : s.val < 1 + m
      · have hs_ne0 : s ≠ ⟨0, by omega⟩ := fun h => hs0 (congrArg Fin.val h)
        have hs_ne_r : s ≠ r := fun h => by
          have := congrArg Fin.val h
          omega
        simp only [satBasis, hr0, hrm, hs0, hsm, hs_ne0, hs_ne_r, ↓reduceIte, ↓reduceDIte,
          zero_add, add_zero, k]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (Φ k j).1.val + 1 = s.val
        · have hs_eq : s = ⟨(Φ k j).1.val + 1, by omega⟩ := Fin.ext hj.symm
          dsimp only [k] at hj hs_eq
          rw [if_pos hj, if_pos hs_eq]
        · have hs_ne : s ≠ ⟨(Φ k j).1.val + 1, by omega⟩ := fun h => hj (congrArg Fin.val h).symm
          dsimp only [k] at hj hs_ne
          rw [if_neg hj, if_neg hs_ne, zero_mul]
      · have hs_ne0 : s ≠ ⟨0, by omega⟩ := fun h => hs0 (congrArg Fin.val h)
        have hs_ne_lit : ∀ j : Fin 3, s ≠ ⟨(Φ k j).1.val + 1, by omega⟩ := by
          intro j h
          have hv := (Φ k j).1.isLt
          have := congrArg Fin.val h
          simp only at this
          omega
        by_cases hsr : s.val = r.val
        · have hs_eq : s = r := Fin.ext hsr
          simp only [satBasis, hr0, hrm, hsr, hs_ne0, hs_ne_lit, ↓reduceIte, ↓reduceDIte,
            zero_add, Finset.sum_const_zero, k]
          rw [if_pos hs_eq]
        · have hs_ne_r : s ≠ r := fun h => hsr (congrArg Fin.val h)
          simp only [satBasis, hr0, hrm, hs0, hsm, hsr, hs_ne0, hs_ne_r, hs_ne_lit, ↓reduceIte, ↓reduceDIte,
            zero_mul, add_zero, Finset.sum_const_zero, k]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_comm]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [add_mul, Finset.sum_mul]
  have hcomb :
      (∑ j : Fin 3, (if (Φ k j).2 then (0 : ℚ) else 1) * z ⟨0, by omega⟩) +
      (∑ j : Fin 3, (if (Φ k j).2 then (1 : ℚ) else -1) * z ⟨(Φ k j).1.val + 1, by omega⟩) =
      ∑ j : Fin 3,
        if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by omega⟩
        else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by omega⟩ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases (Φ k j).2
    · simp
      ring
    · simp
  linarith

lemma satBasis_injective {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool) :
    Function.Injective (satBasis Φ).mulVec := by
  intro u v huv
  have hsub : satBasis Φ *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  have hz0 : (u - v) ⟨0, by omega⟩ = 0 := by
    have h := congrFun hsub ⟨0, by omega⟩
    rw [satBasis_mulVec_zero] at h
    exact h
  have hvar : ∀ r : Fin (1 + m + c), r.val < 1 + m → (u - v) r = 0 := by
    intro r hrm
    by_cases hr0 : r.val = 0
    · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr]
      exact hz0
    · have h := congrFun hsub r
      rw [satBasis_mulVec_var Φ (u - v) r hr0 hrm, hz0] at h
      simp only [Pi.zero_apply] at h
      linarith
  ext r
  by_cases hrm : r.val < 1 + m
  · have h := hvar r hrm
    simp only [Pi.sub_apply] at h
    linarith
  · have h := congrFun hsub r
    rw [satBasis_mulVec_clause Φ (u - v) r hrm] at h
    have hsum : ∑ j : Fin 3,
        (if (Φ ⟨r.val - (1 + m), by have := r.isLt; omega⟩ j).2 then
          (u - v) ⟨(Φ ⟨r.val - (1 + m), by have := r.isLt; omega⟩ j).1.val + 1, by omega⟩
        else
          (u - v) ⟨0, by omega⟩ -
            (u - v) ⟨(Φ ⟨r.val - (1 + m), by have := r.isLt; omega⟩ j).1.val + 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hv := (Φ ⟨r.val - (1 + m), by have := r.isLt; omega⟩ j).1.isLt
      have h1 := hvar ⟨(Φ ⟨r.val - (1 + m), by have := r.isLt; omega⟩ j).1.val + 1, by omega⟩ (by simp; omega)
      rw [hz0, h1]
      simp
    rw [hsum, hz0] at h
    simp only [Pi.sub_apply, Pi.zero_apply] at h
    linarith

lemma satBasis_entries {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool)
    (r s : Fin (1 + m + c)) :
    ((satBasis Φ) r s).den = 1 ∧ ((satBasis Φ) r s).num.natAbs ≤ 4 := by
  have int_ok : ∀ a : ℤ, a.natAbs ≤ 4 → ((a : ℚ)).den = 1 ∧ ((a : ℚ)).num.natAbs ≤ 4 := by
    intro a ha
    exact ⟨Rat.den_intCast a, by simpa [Rat.num_intCast] using ha⟩
  unfold satBasis
  split_ifs with hr0 hs0 hrm hs0' hsr hs0'' hsm hsr'
  · exact int_ok 1 (by omega)
  · exact int_ok 0 (by omega)
  · exact int_ok (-1) (by omega)
  · exact int_ok 2 (by omega)
  · exact int_ok 0 (by omega)
  · let k : Fin c := ⟨r.val - (1 + m), by have := r.isLt; omega⟩
    let a : ℤ := -2 + ∑ j : Fin 3, if (Φ k j).2 then (0 : ℤ) else 1
    have hcast : (-2 + ∑ j : Fin 3, if (Φ k j).2 then (0 : ℚ) else 1) = (a : ℚ) := by
      simp [a]
    rw [hcast]
    refine int_ok a ?_
    have h0 : (0 : ℤ) ≤ ∑ j : Fin 3, if (Φ k j).2 then (0 : ℤ) else 1 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> omega
    have h3 : (∑ j : Fin 3, if (Φ k j).2 then (0 : ℤ) else 1) ≤ 3 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
        (f := fun j => if (Φ k j).2 then (0 : ℤ) else 1) (g := fun _ => (1 : ℤ))
        (fun j _ => by split_ifs <;> omega)
      simpa using this
    change (-2 + ∑ j : Fin 3, if (Φ k j).2 then (0 : ℤ) else 1).natAbs ≤ 4
    omega
  · let k : Fin c := ⟨r.val - (1 + m), by have := r.isLt; omega⟩
    let a : ℤ := ∑ j : Fin 3,
      if (Φ k j).1.val + 1 = s.val then if (Φ k j).2 then (1 : ℤ) else -1 else 0
    have hcast : (∑ j : Fin 3,
        if (Φ k j).1.val + 1 = s.val then if (Φ k j).2 then (1 : ℚ) else -1 else 0) = (a : ℚ) := by
      simp [a]
    rw [hcast]
    refine int_ok a ?_
    have hlo : (-3 : ℤ) ≤ a := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
        (f := fun _ => (-1 : ℤ))
        (g := fun j => if (Φ k j).1.val + 1 = s.val then if (Φ k j).2 then (1 : ℤ) else -1 else 0)
        (fun j _ => by split_ifs <;> omega)
      simpa [a] using this
    have hhi : a ≤ 3 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
        (f := fun j => if (Φ k j).1.val + 1 = s.val then if (Φ k j).2 then (1 : ℤ) else -1 else 0)
        (g := fun _ => (1 : ℤ))
        (fun j _ => by split_ifs <;> omega)
      simpa [a] using this
    omega
  · exact int_ok 4 (by omega)
  · exact int_ok 0 (by omega)

lemma satBasis_iff {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool) :
    (∃ v, v ≠ 0 ∧ inLattice (satBasis Φ) v ∧ height v = 1 + m + c) ↔ sat3Satisfiable Φ := by
  constructor
  · rintro ⟨v, hv0, ⟨z, rfl⟩, hh⟩
    have hcoord := (height_eq_dim_iff _).mp hh
    have hbound : ∀ (a : ℤ) (r : Fin (1 + m + c)),
        (satBasis Φ *ᵥ fun i => (z i : ℚ)) r = (a : ℚ) → -1 ≤ a ∧ a ≤ 1 := by
      intro a r ha
      have hr := (hcoord r).2
      rw [ha, Rat.num_intCast] at hr
      omega
    have hz0 : -1 ≤ z ⟨0, by omega⟩ ∧ z ⟨0, by omega⟩ ≤ 1 := by
      refine hbound (z ⟨0, by omega⟩) ⟨0, by omega⟩ ?_
      rw [satBasis_mulVec_zero]
    have hvar : ∀ r : Fin (1 + m + c), r.val ≠ 0 → r.val < 1 + m →
        -1 ≤ 2 * z r - z ⟨0, by omega⟩ ∧ 2 * z r - z ⟨0, by omega⟩ ≤ 1 := by
      intro r hr0 hrm
      refine hbound (2 * z r - z ⟨0, by omega⟩) r ?_
      rw [satBasis_mulVec_var Φ (fun i => (z i : ℚ)) r hr0 hrm]
      push_cast
      rfl
    have hclause : ∀ k : Fin c,
        -1 ≤ (∑ j : Fin 3,
          if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
          else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) -
          2 * z ⟨0, by omega⟩ + 4 * z ⟨1 + m + k.val, by have := k.isLt; omega⟩ ∧
        (∑ j : Fin 3,
          if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
          else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) -
          2 * z ⟨0, by omega⟩ + 4 * z ⟨1 + m + k.val, by have := k.isLt; omega⟩ ≤ 1 := by
      intro k
      refine hbound _ ⟨1 + m + k.val, by have := k.isLt; omega⟩ ?_
      have hrm : ¬ (⟨1 + m + k.val, by have := k.isLt; omega⟩ : Fin (1 + m + c)).val < 1 + m := by
        simp
      rw [satBasis_mulVec_clause Φ (fun i => (z i : ℚ)) ⟨1 + m + k.val, by have := k.isLt; omega⟩ hrm]
      have hk_eq : (⟨1 + m + k.val - (1 + m), by have := k.isLt; omega⟩ : Fin c) = k := by
        ext; simp
      simp only [hk_eq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      cases (Φ k j).2 <;> simp
    have hz0_ne : z ⟨0, by omega⟩ ≠ 0 := by
      intro h0
      have hall : ∀ r : Fin (1 + m + c), z r = 0 := by
        intro r
        by_cases hr0 : r.val = 0
        · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hr]
          exact h0
        · by_cases hrm : r.val < 1 + m
          · have hv := hvar r hr0 hrm
            rw [h0] at hv
            omega
          · let k : Fin c := ⟨r.val - (1 + m), by have := r.isLt; omega⟩
            have hc := hclause k
            have hsum0 : ∑ j : Fin 3,
                (if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
                else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hjlt := (Φ k j).1.isLt
              have hjv := hvar ⟨(Φ k j).1.val + 1, by omega⟩ (by simp) (by simp; omega)
              rw [h0] at hjv
              have hjz : z ⟨(Φ k j).1.val + 1, by omega⟩ = 0 := by omega
              rw [h0, hjz]
              simp
            have hr_eq : (⟨1 + m + k.val, by have := k.isLt; omega⟩ : Fin (1 + m + c)) = r := by
              ext; simp [k]; omega
            rw [hsum0, h0, hr_eq] at hc
            omega
      apply hv0
      have hzfun : (fun i => (z i : ℚ)) = 0 := by
        ext i; simp [hall i]
      rw [hzfun, mulVec_zero]
    have hsgn : z ⟨0, by omega⟩ = 1 ∨ z ⟨0, by omega⟩ = -1 := by omega
    let s : ℤ := z ⟨0, by omega⟩
    let z' : Fin (1 + m + c) → ℤ := fun i => s * z i
    have hvar' : ∀ i : Fin m, z' ⟨i.val + 1, by omega⟩ = 0 ∨ z' ⟨i.val + 1, by omega⟩ = 1 := by
      intro i
      have hv := hvar ⟨i.val + 1, by omega⟩ (by simp) (by simp; have := i.isLt; omega)
      dsimp only [z', s]
      rcases hsgn with h | h <;> rw [h] at hv ⊢ <;> omega
    refine ⟨fun i => decide (z' ⟨i.val + 1, by omega⟩ = 1), fun k => ?_⟩
    have hc := hclause k
    have hc' :
        -1 ≤ (∑ j : Fin 3,
          if (Φ k j).2 then z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
          else 1 - z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) -
          2 + 4 * z' ⟨1 + m + k.val, by have := k.isLt; omega⟩ ∧
        (∑ j : Fin 3,
          if (Φ k j).2 then z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
          else 1 - z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) -
          2 + 4 * z' ⟨1 + m + k.val, by have := k.isLt; omega⟩ ≤ 1 := by
      have hw : (∑ j : Fin 3,
            if (Φ k j).2 then z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
            else 1 - z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) -
            2 + 4 * z' ⟨1 + m + k.val, by have := k.isLt; omega⟩ =
          s * ((∑ j : Fin 3,
            if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
            else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) -
            2 * z ⟨0, by omega⟩ + 4 * z ⟨1 + m + k.val, by have := k.isLt; omega⟩) := by
        rw [mul_add, mul_sub, Finset.mul_sum]
        have hsum_eq :
            ∑ j : Fin 3, (if (Φ k j).2 then z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
              else 1 - z' ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) =
            ∑ j : Fin 3, s * (if (Φ k j).2 then z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩
              else z ⟨0, by omega⟩ - z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (Φ k j).2
          · simp only [Bool.false_eq_true, ↓reduceIte, z', s]
            rcases hsgn with h | h <;> rw [h] <;> ring
          · simp [z', s]
        rw [hsum_eq]
        dsimp only [z', s]
        rcases hsgn with h | h <;> rw [h] <;> ring
      rw [hw]
      have hs_cases : s = 1 ∨ s = -1 := hsgn
      rcases hs_cases with hs1 | hs1
      · rw [hs1, one_mul]; exact hc
      · rw [hs1]; constructor <;> linarith [hc.1, hc.2]
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ j : Fin 3,
        (if (Φ k j).2 then z' ⟨(Φ k j).1.val + 1, by omega⟩
        else 1 - z' ⟨(Φ k j).1.val + 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := hnone j
      have h01 := hvar' (Φ k j).1
      cases hb : (Φ k j).2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        rcases h01 with h0 | h1
        · simp [h0] at hj
        · omega
      · simp only [hb, ↓reduceIte] at hj ⊢
        rcases h01 with h0 | h1
        · exact h0
        · simp [h1] at hj
    simp only [hsum0] at hc'
    omega
  · rintro ⟨α, hα⟩
    let z : Fin (1 + m + c) → ℤ := fun r =>
      if hr0 : r.val = 0 then 1
      else if hr : r.val < 1 + m then
        if α ⟨r.val - 1, by omega⟩ then 1 else 0
      else 0
    refine ⟨satBasis Φ *ᵥ (fun i => (z i : ℚ)), ?_, ⟨z, rfl⟩, ?_⟩
    · intro h0
      have h := congrFun h0 ⟨0, by omega⟩
      rw [satBasis_mulVec_zero] at h
      simp [z] at h
    · rw [height_eq_dim_iff]
      have int_ok : ∀ a : ℤ, -1 ≤ a → a ≤ 1 →
          ((a : ℚ)).den = 1 ∧ ((a : ℚ)).num.natAbs ≤ 1 := by
        intro a h1 h2
        exact ⟨Rat.den_intCast a, by rw [Rat.num_intCast]; omega⟩
      intro r
      by_cases hr0 : r.val = 0
      · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hr, satBasis_mulVec_zero]
        exact int_ok 1 (by omega) (by omega)
      · by_cases hrm : r.val < 1 + m
        · rw [satBasis_mulVec_var Φ (fun i => (z i : ℚ)) r hr0 hrm]
          have hz0' : z ⟨0, by omega⟩ = 1 := by dsimp only [z]; simp
          have hval : 2 * (z r : ℚ) - (z ⟨0, by omega⟩ : ℚ) =
              ((2 * z r - 1 : ℤ) : ℚ) := by
            rw [hz0']; push_cast; ring
          rw [hval]
          have hzr01 : z r = 0 ∨ z r = 1 := by
            dsimp only [z]
            rw [dif_neg hr0, dif_pos hrm]
            split_ifs <;> omega
          exact int_ok (2 * z r - 1) (by omega) (by omega)
        · rw [satBasis_mulVec_clause Φ (fun i => (z i : ℚ)) r hrm]
          let k : Fin c := ⟨r.val - (1 + m), by have := r.isLt; omega⟩
          have hz0 : z ⟨0, by omega⟩ = 1 := by dsimp only [z]; simp
          have hzr : z r = 0 := by
            dsimp only [z]
            rw [dif_neg hr0, dif_neg hrm]
          let litInt : Fin 3 → ℤ := fun j =>
            if α (Φ k j).1 = (Φ k j).2 then 1 else 0
          have hlit : ∀ j : Fin 3,
              (if (Φ k j).2 then (z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩ : ℚ)
               else (z ⟨0, by omega⟩ : ℚ) - (z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩ : ℚ)) =
              (litInt j : ℚ) := by
            intro j
            have hv := (Φ k j).1.isLt
            have hidx : (⟨(Φ k j).1.val + 1 - 1, by omega⟩ : Fin m) = (Φ k j).1 := by
              ext; simp
            have hzj : z ⟨(Φ k j).1.val + 1, by omega⟩ = if α (Φ k j).1 then 1 else 0 := by
              dsimp only [z]
              rw [dif_neg (by simp), dif_pos (by omega), hidx]
            rw [hz0, hzj]
            dsimp only [litInt]
            cases α (Φ k j).1 <;> cases (Φ k j).2 <;> norm_num
          have hcast :
              (∑ j : Fin 3,
                if (Φ k j).2 then (z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩ : ℚ)
                else (z ⟨0, by omega⟩ : ℚ) - (z ⟨(Φ k j).1.val + 1, by have := (Φ k j).1.isLt; omega⟩ : ℚ)) -
              2 * (z ⟨0, by omega⟩ : ℚ) + 4 * (z r : ℚ) =
              (((∑ j : Fin 3, litInt j) - 2 : ℤ) : ℚ) := by
            simp_rw [hlit]
            rw [hz0, hzr]
            push_cast
            ring
          rw [hcast]
          obtain ⟨j₀, hj₀⟩ := hα k
          have hge1 : (1 : ℤ) ≤ ∑ j : Fin 3, litInt j := by
            have h1 : litInt j₀ = 1 := by simp [litInt, hj₀]
            have hle := Finset.single_le_sum (f := litInt)
              (fun j _ => by simp only [litInt]; split_ifs <;> omega) (Finset.mem_univ j₀)
            omega
          have hle3 : (∑ j : Fin 3, litInt j) ≤ 3 := by
            have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
              (f := litInt) (g := fun _ => (1 : ℤ))
              (fun j _ => by simp only [litInt]; split_ifs <;> omega)
            simpa using this
          exact int_ok ((∑ j : Fin 3, litInt j) - 2) (by omega) (by omega)

lemma part2 :
    ∀ (m c : ℕ) (Φ : Fin c → Fin 3 → Fin m × Bool),
      Function.Injective (satBasis Φ).mulVec ∧
      (∀ r s, ((satBasis Φ) r s).den = 1 ∧ ((satBasis Φ) r s).num.natAbs ≤ 4) ∧
      (∀ v : Fin (1 + m + c) → ℚ, 1 + m + c ≤ height v) ∧
      ((∃ v, v ≠ 0 ∧ inLattice (satBasis Φ) v ∧ height v = 1 + m + c) ↔
        sat3Satisfiable Φ) :=
  fun _ _ Φ =>
    ⟨satBasis_injective Φ, satBasis_entries Φ, height_ge_dim, satBasis_iff Φ⟩

/-! Part 3: Factoring barrier in dimension 2 -/

lemma rat_div_nat_num_den (m : ℤ) (N : ℕ) (hN : 0 < N) :
    ((m : ℚ) / (N : ℚ)).num.natAbs = m.natAbs / Nat.gcd m.natAbs N ∧
    ((m : ℚ) / (N : ℚ)).den = N / Nat.gcd m.natAbs N := by
  let q : ℚ := (m : ℚ) / (N : ℚ)
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hmulQ : (q.num : ℚ) * (N : ℚ) = (m : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (m : ℚ) / (N : ℚ) := Rat.num_div_den q
    field_simp [hqd0, hN0] at h1
    linarith
  have hmulZ : q.num * (N : ℤ) = m * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : q.num.natAbs * N = m.natAbs * q.den := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  let g := Nat.gcd m.natAbs N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  let a := m.natAbs / g
  let b := N / g
  have ha_eq : g * a = m.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb_eq : g * b = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hred : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hmul' : q.num.natAbs * b = a * q.den := by
    have : g * (q.num.natAbs * b) = g * (a * q.den) := by
      calc g * (q.num.natAbs * b) = q.num.natAbs * (g * b) := by ring
        _ = q.num.natAbs * N := by rw [hb_eq]
        _ = m.natAbs * q.den := hmulN
        _ = (g * a) * q.den := by rw [ha_eq]
        _ = g * (a * q.den) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hden_dvd : q.den ∣ b := by
    have h1 : q.den ∣ q.num.natAbs * b := ⟨a, by linarith⟩
    exact hred.symm.dvd_of_dvd_mul_left h1
  have hb_dvd : b ∣ q.den := by
    have h1 : b ∣ a * q.den := ⟨q.num.natAbs, by linarith⟩
    exact hab.symm.dvd_of_dvd_mul_left h1
  have hden_eq : q.den = b := Nat.dvd_antisymm hden_dvd hb_dvd
  have hb_pos : 0 < b := hden_eq ▸ q.den_pos
  have hnum_eq : q.num.natAbs = a := by
    rw [hden_eq] at hmul'
    exact Nat.eq_of_mul_eq_mul_right hb_pos hmul'
  exact ⟨hnum_eq, hden_eq⟩

lemma factorBasis_mulVec (N : ℕ) (u : Fin 2 → ℚ) :
    (factorBasis N *ᵥ u) 0 = u 0 / (N : ℚ) + ((N : ℚ) + 1) * u 1 ∧
    (factorBasis N *ᵥ u) 1 = u 0 := by
  constructor
  · simp [factorBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  · simp [factorBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma gcd_add_mul_natAbs (k l : ℤ) (N M : ℕ) :
    Nat.gcd (k + (N : ℤ) * (M : ℤ) * l).natAbs N = Nat.gcd k.natAbs N := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : (Nat.gcd (k + (N : ℤ) * (M : ℤ) * l).natAbs N : ℤ) ∣ k + (N : ℤ) * (M : ℤ) * l :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (k + (N : ℤ) * (M : ℤ) * l).natAbs N : ℤ) ∣ (N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hd3 : (Nat.gcd (k + (N : ℤ) * (M : ℤ) * l).natAbs N : ℤ) ∣ k := by
      have h := dvd_sub hd1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 (M : ℤ)) l)
      simpa using h
    exact Int.natCast_dvd.mp hd3
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : (Nat.gcd k.natAbs N : ℤ) ∣ k :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd k.natAbs N : ℤ) ∣ (N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hd3 : (Nat.gcd k.natAbs N : ℤ) ∣ k + (N : ℤ) * (M : ℤ) * l :=
      dvd_add hd1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 (M : ℤ)) l)
    exact Int.natCast_dvd.mp hd3

lemma part3 :
    ∀ N : ℕ, 2 ≤ N →
      Function.Injective (factorBasis N).mulVec ∧
      height (factorBasis N *ᵥ Pi.single 0 1) = N + 1 ∧
      (∀ d : ℕ, 1 ≤ d → d ∣ N →
        ∃ v, v ≠ 0 ∧ inLattice (factorBasis N) v ∧ height v = d + N / d) ∧
      (∀ v, v ≠ 0 → inLattice (factorBasis N) v →
        let g := Nat.gcd (v 1).num.natAbs N
        1 ≤ g ∧ g ∣ N ∧ g + N / g ≤ height v) ∧
      (∀ v, v ≠ 0 → inLattice (factorBasis N) v → height v < N + 1 →
        let g := Nat.gcd (v 1).num.natAbs N
        1 < g ∧ g < N ∧ g ∣ N) ∧
      ((∃ v, v ≠ 0 ∧ inLattice (factorBasis N) v ∧ height v < N + 1) ↔
        ¬ Nat.Prime N) := by
  intro N hN
  have hNpos : 0 < N := by omega
  have hinj : Function.Injective (factorBasis N).mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    rw [(factorBasis_mulVec N u).1, (factorBasis_mulVec N v).1] at h0
    rw [(factorBasis_mulVec N u).2, (factorBasis_mulVec N v).2] at h1
    have hN1 : ((N : ℚ) + 1) ≠ 0 := by positivity
    rw [h1] at h0
    have hu1 : u 1 = v 1 := mul_left_cancel₀ hN1 (by linarith)
    ext i
    fin_cases i
    · exact h1
    · exact hu1
  have hbasis_ht : height (factorBasis N *ᵥ Pi.single 0 1) = N + 1 := by
    have h0 : (factorBasis N *ᵥ Pi.single 0 1) 0 = (1 : ℚ) / (N : ℚ) := by
      rw [(factorBasis_mulVec N _).1]
      simp
    have h1 : (factorBasis N *ᵥ Pi.single 0 1) 1 = 1 := by
      rw [(factorBasis_mulVec N _).2]
      simp
    have hnd := rat_div_nat_num_den 1 N hNpos
    simp only [Int.cast_one, Int.natAbs_one, Nat.gcd_one_left, Nat.div_one] at hnd
    rw [height, Fin.sum_univ_two, h0, h1, hnd.1, hnd.2]
    simp
    omega
  have hach : ∀ d : ℕ, 1 ≤ d → d ∣ N →
      ∃ v, v ≠ 0 ∧ inLattice (factorBasis N) v ∧ height v = d + N / d := by
    intro d hd1 hdN
    let z : Fin 2 → ℤ := ![((d : ℤ)), 0]
    let v := factorBasis N *ᵥ (fun i => (z i : ℚ))
    have hv0 : v 0 = (d : ℚ) / (N : ℚ) := by
      dsimp only [v]
      rw [(factorBasis_mulVec N _).1]
      simp [z]
    have hv1 : v 1 = (d : ℚ) := by
      dsimp only [v]
      rw [(factorBasis_mulVec N _).2]
      simp [z]
    have hne : v ≠ 0 := by
      intro h
      have := congrFun h 1
      rw [hv1] at this
      simp only [Pi.zero_apply] at this
      have : d = 0 := by exact_mod_cast this
      omega
    have hgcd : Nat.gcd d N = d := Nat.gcd_eq_left hdN
    have hnd := rat_div_nat_num_den (d : ℤ) N hNpos
    simp only [Int.cast_natCast, Int.natAbs_natCast, hgcd, Nat.div_self (by omega : 0 < d)] at hnd
    have hq_pos : 1 ≤ N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdN) (by omega)
    refine ⟨v, hne, ⟨z, rfl⟩, ?_⟩
    rw [height, Fin.sum_univ_two, hv0, hv1, hnd.1, hnd.2, Rat.num_natCast, Rat.den_natCast]
    simp only [Int.natAbs_natCast]
    omega
  have hlb : ∀ v, v ≠ 0 → inLattice (factorBasis N) v →
      let g := Nat.gcd (v 1).num.natAbs N
      1 ≤ g ∧ g ∣ N ∧ g + N / g ≤ height v := by
    rintro v hv0 ⟨z, rfl⟩
    let k : ℤ := z 0
    let l : ℤ := z 1
    have hv1 : (factorBasis N *ᵥ fun i => (z i : ℚ)) 1 = (k : ℚ) := by
      rw [(factorBasis_mulVec N _).2]
    have hv0_eq : (factorBasis N *ᵥ fun i => (z i : ℚ)) 0 =
        ((k + (N : ℤ) * ((N + 1 : ℕ) : ℤ) * l : ℤ) : ℚ) / (N : ℚ) := by
      rw [(factorBasis_mulVec N _).1]
      have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
      push_cast
      field_simp [hN0]
      ring
    have hv1_abs : ((factorBasis N *ᵥ fun i => (z i : ℚ)) 1).num.natAbs = k.natAbs := by
      rw [hv1, Rat.num_intCast]
    have hv1_den : ((factorBasis N *ᵥ fun i => (z i : ℚ)) 1).den = 1 := by
      rw [hv1, Rat.den_intCast]
    dsimp only
    rw [hv1_abs]
    set g := Nat.gcd k.natAbs N
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hNpos
    have hgN : g ∣ N := Nat.gcd_dvd_right _ _
    refine ⟨hg1, hgN, ?_⟩
    have hht : height (factorBasis N *ᵥ fun i => (z i : ℚ)) =
        max ((factorBasis N *ᵥ fun i => (z i : ℚ)) 0).num.natAbs
            ((factorBasis N *ᵥ fun i => (z i : ℚ)) 0).den +
        max k.natAbs 1 := by
      rw [height, Fin.sum_univ_two, hv1_abs, hv1_den]
    rw [hht]
    by_cases hk0 : k = 0
    · have hl0 : l ≠ 0 := by
        intro hl
        apply hv0
        have hz0 : (fun i => (z i : ℚ)) = 0 := by
          ext i; fin_cases i <;> simp [k, l, hk0, hl]
        rw [hz0, mulVec_zero]
      have hv0_int : (factorBasis N *ᵥ fun i => (z i : ℚ)) 0 = (((N + 1 : ℕ) * l : ℤ) : ℚ) := by
        rw [(factorBasis_mulVec N _).1]
        simp [k, l, hk0]
      have hnum0 : ((factorBasis N *ᵥ fun i => (z i : ℚ)) 0).num.natAbs = (N + 1) * l.natAbs := by
        rw [hv0_int, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast]
      have hg_eq : g = N := by simp [g, hk0]
      have hl_ge1 : 1 ≤ l.natAbs := Int.natAbs_pos.mpr hl0
      have hmul_ge : N + 1 ≤ (N + 1) * l.natAbs := Nat.le_mul_of_pos_right _ hl_ge1
      have hndiv : N / N = 1 := Nat.div_self hNpos
      rw [hg_eq, hndiv, hnum0]
      omega
    · have hk_ge1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      have hg_le_k : g ≤ k.natAbs := Nat.le_of_dvd hk_ge1 (Nat.gcd_dvd_left _ _)
      have hnd := rat_div_nat_num_den (k + (N : ℤ) * ((N + 1 : ℕ) : ℤ) * l) N hNpos
      rw [gcd_add_mul_natAbs] at hnd
      have hden0 : ((factorBasis N *ᵥ fun i => (z i : ℚ)) 0).den = N / g := by
        rw [hv0_eq]
        exact hnd.2
      rw [hden0]
      omega
  have hfactor : ∀ v, v ≠ 0 → inLattice (factorBasis N) v → height v < N + 1 →
      let g := Nat.gcd (v 1).num.natAbs N
      1 < g ∧ g < N ∧ g ∣ N := by
    intro v hv0 hvL hlt
    obtain ⟨hg1, hgN, hge⟩ := hlb v hv0 hvL
    dsimp only at hg1 hgN hge ⊢
    set g := Nat.gcd (v 1).num.natAbs N
    have hgleN : g ≤ N := Nat.le_of_dvd hNpos hgN
    have hg_ne1 : g ≠ 1 := by
      intro h1
      rw [h1, Nat.div_one] at hge
      omega
    have hg_neN : g ≠ N := by
      intro h2
      rw [h2, Nat.div_self hNpos] at hge
      omega
    exact ⟨by omega, by omega, hgN⟩
  have hcomp : (∃ v, v ≠ 0 ∧ inLattice (factorBasis N) v ∧ height v < N + 1) ↔ ¬ Nat.Prime N := by
    constructor
    · rintro ⟨v, hv0, hvL, hlt⟩ hprime
      obtain ⟨h1, h2, hdvd⟩ := hfactor v hv0 hvL hlt
      rcases hprime.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
    · intro hnp
      obtain ⟨d, hdvd, hd1, hdN⟩ := (Nat.exists_dvd_of_not_prime2 (by omega) hnp)
      obtain ⟨v, hv0, hvL, hht⟩ := hach d (by omega) hdvd
      refine ⟨v, hv0, hvL, ?_⟩
      have hq_ge2 : 2 ≤ N / d := by
        have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
        by_contra hlt2
        have hq_le1 : N / d ≤ 1 := by omega
        have : d * (N / d) ≤ d * 1 := Nat.mul_le_mul_left d hq_le1
        omega
      have hprod : (d - 1) * (N / d - 1) ≥ 1 :=
        Nat.mul_pos (by omega) (by omega)
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
      have hsum_lt : d + N / d < N + 1 := by
        nlinarith
      omega
  exact ⟨hinj, hbasis_ht, hach, hlb, hfactor, hcomp⟩

end OMA.P_mo_106340_c3

theorem OMA.solution : type_of% @OMA.S_mo_106340_c3.main :=
  ⟨OMA.P_mo_106340_c3.part1, OMA.P_mo_106340_c3.part2, OMA.P_mo_106340_c3.part3⟩
