import OMAStatements.S_mo_385079_c3

/-!
Disproof of `OMA.S_mo_385079_c3.main` in the fixed torsion-free abelian group `ℤ`.

Fix `C = 41 / 10` and `ε = 1 / 10`. Suppose `d` works for `G = ℤ`.
Choose `r ≥ 10` large enough (as a function of `d`), set `k = r + 2` and
`M = 10 * k^2`. For any `r`-element subset `S₀ ⊆ {1, ..., M - 2}`, let
`A₁ = {0, M - 1} ∪ S₀` and define
  `A = B = {0, ..., M - 1} ∪ {10 M + x : x ∈ A₁} ⊂ ℤ`.
Then `|A| = |B| = M + k` and `|A + B| ≤ (2M - 1) + (2M - 1) + k^2 ≤ (41/10) |A|`.

Any `d`-structured cover `A' ⊇ A, B' ⊇ B` with `|A' + B'| ≤ (42/10) |A|` satisfies
`|A'| ≤ 5M` and its layer-1 slice `A'₁ = {y < M : 10M + y ∈ A'}` has `|A'₁| ≤ M / 4`.
Because `ℤ` is torsion-free, every nonzero step length `N_i` of a GAP inside `A'`
is bounded by `5M`. Passing to `ℚ`-linear spans of at most `d + 1` hitting index
vectors shows that each GAP slice `P ∩ (10M + [0, M - 1])` is uniquely determined by
a finite code of size at most `(6M)^(d^2 + 3d + 2)`. Hence at most `(6M)^E` small
slices can arise from all `d`-structured covers with `|A'| ≤ 5M`. Since
`(6M)^E < 2^r` and `2^r * choose (M / 4) r ≤ choose (M - 2) r`, some `S₀` cannot
be covered by any such `A'₁`, contradiction.
-/

open OMA.S_mo_385079_c3 Finset

namespace OMA.P_mo_385079_c3

lemma sq_lt_two_pow (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 2 * k + 1 < k ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    rw [h2, pow_succ 2 k]
    omega

lemma exists_r_large (E : ℕ) : ∃ r : ℕ, 10 ≤ r ∧ (60 * (r + 2) ^ 2) ^ E < 2 ^ r := by
  let s : ℕ := 10 * E + 5
  let r : ℕ := 2 ^ s
  refine ⟨r, ?_, ?_⟩
  · have h5 : 5 ≤ s := by omega
    have h32 : 2 ^ 5 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5
    dsimp [r]
    omega
  · have hr2 : 2 ≤ r := by
      have h5 : 5 ≤ s := by omega
      have h32 : 2 ^ 5 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5
      dsimp [r]
      omega
    have hbase : 60 * (r + 2) ^ 2 ≤ 2 ^ (2 * s + 8) := by
      have h1 : 60 * (r + 2) ^ 2 ≤ 256 * r ^ 2 := by nlinarith
      have h2 : 256 * r ^ 2 = 2 ^ (2 * s + 8) := by
        dsimp [r]
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]
        ring_nf
      omega
    have hpow : (60 * (r + 2) ^ 2) ^ E ≤ 2 ^ ((2 * s + 8) * E) := by
      calc (60 * (r + 2) ^ 2) ^ E
          ≤ (2 ^ (2 * s + 8)) ^ E := Nat.pow_le_pow_left hbase E
        _ = 2 ^ ((2 * s + 8) * E) := by rw [← pow_mul]
    have hexp : (2 * s + 8) * E < r := by
      have hsq : s ^ 2 < 2 ^ s := sq_lt_two_pow s (by omega)
      have hlin : (2 * s + 8) * E ≤ s ^ 2 := by
        dsimp [s]
        nlinarith
      dsimp [r]
      omega
    exact lt_of_le_of_lt hpow (Nat.pow_lt_pow_right (by norm_num) hexp)

lemma two_pow_mul_descFactorial_le {m N : ℕ} (h : 2 * m ≤ N) (r : ℕ) :
    2 ^ r * m.descFactorial r ≤ N.descFactorial r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hstep : 2 * (m - k) ≤ N - k := by omega
    calc 2 ^ k * 2 * ((m - k) * m.descFactorial k)
        = (2 * (m - k)) * (2 ^ k * m.descFactorial k) := by ring
      _ ≤ (N - k) * N.descFactorial k := Nat.mul_le_mul hstep ih

lemma two_pow_mul_choose_le {m N : ℕ} (h : 2 * m ≤ N) (r : ℕ) :
    2 ^ r * m.choose r ≤ N.choose r := by
  have hpos : 0 < r.factorial := Nat.factorial_pos r
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc r.factorial * (2 ^ r * m.choose r)
      = 2 ^ r * (r.factorial * m.choose r) := by ring
    _ = 2 ^ r * m.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ N.descFactorial r := two_pow_mul_descFactorial_le h r
    _ = r.factorial * N.choose r := by rw [Nat.descFactorial_eq_factorial_mul_choose]

abbrev GapCode (d M : ℕ) :=
  Option ((Fin d → Fin (5 * M + 1)) ×
          (Fin (d + 1) → Fin d → Fin (5 * M)) ×
          (Fin (d + 1) → Fin M))

def liftVec {d : ℕ} (k : Fin d → ℕ) : Option (Fin d) → ℚ
  | none => 1
  | some i => (k i : ℚ)

def evalLin {d : ℕ} (v₀ : ℤ) (v : Fin d → ℤ) : (Option (Fin d) → ℚ) →ₗ[ℚ] ℚ where
  toFun w := w none * (v₀ : ℚ) + ∑ i : Fin d, w (some i) * (v i : ℚ)
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

lemma evalLin_liftVec {d : ℕ} (v₀ : ℤ) (v : Fin d → ℤ) (k : Fin d → ℕ) :
    evalLin v₀ v (liftVec k) = ((v₀ + ∑ i : Fin d, k i • v i : ℤ) : ℚ) := by
  simp only [evalLin, LinearMap.coe_mk, AddHom.coe_mk, liftVec, one_mul,
    Int.cast_add, Int.cast_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

def Encodes (d M : ℕ) (c : GapCode d M) (S : Finset (Fin M)) : Prop :=
  match c with
  | none => S = ∅
  | some (N, u, x) =>
    ∃ (v₀ : ℤ) (v : Fin d → ℤ),
      (∀ y : Fin M, y ∈ S ↔ ∃ k : Fin d → ℕ, (∀ i, k i < (N i).val) ∧
        ((10 * M + y.val : ℕ) : ℤ) = v₀ + ∑ i, k i • v i) ∧
      (∀ t : Fin (d + 1), evalLin v₀ v (liftVec (fun i => (u t i).val)) =
        ((10 * M + (x t).val : ℕ) : ℚ)) ∧
      (∀ k : Fin d → ℕ, (∀ i, k i < (N i).val) →
        (∃ y : Fin M, ((10 * M + y.val : ℕ) : ℤ) = v₀ + ∑ i, k i • v i) →
        liftVec k ∈ Submodule.span ℚ
          (Set.range (fun t : Fin (d + 1) => liftVec (fun i => (u t i).val))))

lemma encodes_unique {d M : ℕ} {c : GapCode d M} {S₁ S₂ : Finset (Fin M)}
    (h₁ : Encodes d M c S₁) (h₂ : Encodes d M c S₂) : S₁ = S₂ := by
  rcases c with _ | ⟨N, u, x⟩
  · exact h₁.trans h₂.symm
  · rcases h₁ with ⟨v₀, v, hS₁, hu₁, hspan₁⟩
    rcases h₂ with ⟨v₀', v', hS₂, hu₂, hspan₂⟩
    have heq : ∀ w ∈ Submodule.span ℚ
        (Set.range (fun t : Fin (d + 1) => liftVec (fun i => (u t i).val))),
        evalLin v₀ v w = evalLin v₀' v' w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨t, rfl⟩
        rw [hu₁ t, hu₂ t]
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => simp [ha]
    ext y
    constructor
    · intro hy
      obtain ⟨k, hkN, hkeq⟩ := (hS₁ y).mp hy
      have hmem := hspan₁ k hkN ⟨y, hkeq⟩
      have hval := heq (liftVec k) hmem
      rw [evalLin_liftVec, evalLin_liftVec] at hval
      have hkeq' : ((10 * M + y.val : ℕ) : ℤ) = v₀' + ∑ i, k i • v' i := by
        rw [hkeq]
        exact Int.cast_injective hval
      exact (hS₂ y).mpr ⟨k, hkN, hkeq'⟩
    · intro hy
      obtain ⟨k, hkN, hkeq⟩ := (hS₂ y).mp hy
      have hmem := hspan₂ k hkN ⟨y, hkeq⟩
      have hval := heq (liftVec k) hmem
      rw [evalLin_liftVec, evalLin_liftVec] at hval
      have hkeq' : ((10 * M + y.val : ℕ) : ℤ) = v₀ + ∑ i, k i • v i := by
        rw [hkeq]
        exact Int.cast_injective hval.symm
      exact (hS₁ y).mpr ⟨k, hkN, hkeq'⟩

lemma card_gapCode_le (d M : ℕ) (hM : 1 ≤ M) :
    Fintype.card (GapCode d M) ≤ (6 * M) ^ (d * d + 3 * d + 2) := by
  simp only [GapCode, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  have h1 : (5 * M + 1) ^ d ≤ (6 * M) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : ((5 * M) ^ d) ^ (d + 1) ≤ (6 * M) ^ (d * (d + 1)) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have h3 : M ^ (d + 1) ≤ (6 * M) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
  have hprod : (5 * M + 1) ^ d * (((5 * M) ^ d) ^ (d + 1) * M ^ (d + 1)) ≤
      (6 * M) ^ (d * d + 3 * d + 1) := by
    calc (5 * M + 1) ^ d * (((5 * M) ^ d) ^ (d + 1) * M ^ (d + 1))
        ≤ (6 * M) ^ d * ((6 * M) ^ (d * (d + 1)) * (6 * M) ^ (d + 1)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
      _ = (6 * M) ^ (d + (d * (d + 1) + (d + 1))) := by rw [← pow_add, ← pow_add]
      _ = (6 * M) ^ (d * d + 3 * d + 1) := by congr 1; ring
  have hpos : 1 ≤ (6 * M) ^ (d * d + 3 * d + 1) := Nat.one_le_pow _ _ (by omega)
  have h6 : 2 ≤ 6 * M := by omega
  calc (5 * M + 1) ^ d * (((5 * M) ^ d) ^ (d + 1) * M ^ (d + 1)) + 1
      ≤ (6 * M) ^ (d * d + 3 * d + 1) + (6 * M) ^ (d * d + 3 * d + 1) := by omega
    _ = (6 * M) ^ (d * d + 3 * d + 1) * 2 := by ring
    _ ≤ (6 * M) ^ (d * d + 3 * d + 1) * (6 * M) := Nat.mul_le_mul_left _ h6
    _ = (6 * M) ^ (d * d + 3 * d + 2) := by rw [← pow_succ]

lemma exists_bounded_gap {d M : ℕ} (hM : 1 ≤ M) {P : Set ℤ} {A' : Finset ℤ}
    (hP : IsGAP d P) (hsub : P ⊆ (A' : Set ℤ)) (hcard : A'.card ≤ 5 * M) :
    ∃ (v₀ : ℤ) (v : Fin d → ℤ) (N : Fin d → ℕ),
      (∀ i, 1 ≤ N i) ∧ (∀ i, N i ≤ 5 * M) ∧
      P = {x | ∃ m : Fin d → ℕ, (∀ i, m i < N i) ∧ x = v₀ + ∑ i, m i • v i} := by
  classical
  rcases hP with ⟨v₀, v, N, hN1, hPeq⟩
  let N' : Fin d → ℕ := fun i => if v i = 0 then 1 else N i
  refine ⟨v₀, v, N', ?_, ?_, ?_⟩
  · intro i
    dsimp [N']
    split_ifs
    · omega
    · exact hN1 i
  · intro i
    dsimp [N']
    split_ifs with hv
    · omega
    · let f : Fin (N i) → ℤ := fun t => v₀ + t.val • v i
      have hmaps : ∀ t : Fin (N i), f t ∈ A' := by
        intro t
        apply hsub
        rw [hPeq]
        refine ⟨Function.update (fun _ => 0) i t.val, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst hj; simp [t.isLt]
          · simp [Function.update_of_ne hj]
            have := hN1 j; omega
        · dsimp [f]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [Function.update_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      have hinj : Function.Injective f := by
        intro t₁ t₂ ht
        dsimp [f] at ht
        have h1 : (t₁.val : ℤ) * v i = (t₂.val : ℤ) * v i := by
          simpa [nsmul_eq_mul] using add_left_cancel ht
        have h2 : (t₁.val : ℤ) = (t₂.val : ℤ) := mul_right_cancel₀ hv h1
        exact Fin.ext (Int.ofNat.inj h2)
      have hle : (Finset.univ : Finset (Fin (N i))).card ≤ A'.card :=
        Finset.card_le_card_of_injOn f (fun t _ => hmaps t) (fun _ _ _ _ h => hinj h)
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
  · rw [hPeq]
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨fun i => if v i = 0 then 0 else m i, ?_, ?_⟩
      · intro i
        dsimp [N']
        split_ifs
        · omega
        · exact hm i
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        dsimp only
        split_ifs with hv
        · simp [hv]
        · rfl
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m, ?_, rfl⟩
      intro i
      have hmi := hm i
      dsimp [N'] at hmi
      split_ifs at hmi
      · have := hN1 i; omega
      · exact hmi

lemma exists_encodes_of_isGAP {d M : ℕ} (hM : 1 ≤ M) {P : Set ℤ} {A' : Finset ℤ}
    (hP : IsGAP d P) (hsub : P ⊆ (A' : Set ℤ)) (hcard : A'.card ≤ 5 * M)
    (S : Finset (Fin M)) (hS : ∀ y : Fin M, y ∈ S ↔ ((10 * M + y.val : ℕ) : ℤ) ∈ P) :
    ∃ c : GapCode d M, Encodes d M c S := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨v₀, v, N, hN1, hN5, hPeq⟩ := exists_bounded_gap hM hP hsub hcard
    let U : Set (Option (Fin d) → ℚ) :=
      {w | ∃ k : Fin d → ℕ, (∀ i, k i < N i) ∧
        (∃ y : Fin M, ((10 * M + y.val : ℕ) : ℤ) = v₀ + ∑ i, k i • v i) ∧ w = liftVec k}
    obtain ⟨y₀, hy₀⟩ := hSne
    have hy₀P : ((10 * M + y₀.val : ℕ) : ℤ) ∈ P := (hS y₀).mp hy₀
    rw [hPeq] at hy₀P
    obtain ⟨k₀, hk₀N, hk₀eq⟩ := hy₀P
    have hUne : U.Nonempty := ⟨liftVec k₀, k₀, hk₀N, ⟨y₀, hk₀eq⟩, rfl⟩
    obtain ⟨B, hBU, hBspan, hBli⟩ := exists_linearIndependent ℚ U
    have hBne : B.Nonempty := by
      by_contra hBe
      rw [Set.not_nonempty_iff_eq_empty] at hBe
      rw [hBe, Submodule.span_empty] at hBspan
      have hmem : liftVec k₀ ∈ (⊥ : Submodule ℚ (Option (Fin d) → ℚ)) := by
        rw [hBspan]
        exact Submodule.subset_span ⟨k₀, hk₀N, ⟨y₀, hk₀eq⟩, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hnone := congrFun hmem none
      simp [liftVec] at hnone
    have : Finite B := hBli.finite
    let _ : Fintype B := Fintype.ofFinite B
    have hBcard : Fintype.card B ≤ d + 1 := by
      have h1 : Fintype.card B ≤ Module.finrank ℚ (Option (Fin d) → ℚ) :=
        hBli.fintype_card_le_finrank
      have h2 : Module.finrank ℚ (Option (Fin d) → ℚ) = d + 1 := by
        rw [Module.finrank_pi, Fintype.card_option, Fintype.card_fin]
      exact h1.trans_eq h2
    obtain ⟨b₀, hb₀⟩ := hBne
    let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
    let g : Fin (d + 1) → B := fun t =>
      if ht : t.val < Fintype.card B then e ⟨t.val, ht⟩ else ⟨b₀, hb₀⟩
    have hgrange : Set.range (fun t : Fin (d + 1) => (g t : Option (Fin d) → ℚ)) = B := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        exact (g t).2
      · intro hw
        let idx : Fin (Fintype.card B) := Fintype.equivFin B ⟨w, hw⟩
        refine ⟨⟨idx.val, by omega⟩, ?_⟩
        dsimp [g]
        rw [if_pos idx.isLt]
        have heq : e idx = ⟨w, hw⟩ := (Fintype.equivFin B).symm_apply_apply ⟨w, hw⟩
        exact congrArg Subtype.val heq
    have hpick : ∀ t : Fin (d + 1),
        ∃ (k : Fin d → ℕ) (y : Fin M), (∀ i, k i < N i) ∧
          ((10 * M + y.val : ℕ) : ℤ) = v₀ + ∑ i, k i • v i ∧
          (g t : Option (Fin d) → ℚ) = liftVec k := by
      intro t
      have hmem : (g t : Option (Fin d) → ℚ) ∈ U := hBU (g t).2
      rcases hmem with ⟨k, hkN, ⟨y, hyeq⟩, hweq⟩
      exact ⟨k, y, hkN, hyeq, hweq⟩
    choose kf yf hkfN hyfeq hge using hpick
    let Nf : Fin d → Fin (5 * M + 1) := fun i => ⟨N i, by have := hN5 i; omega⟩
    let uf : Fin (d + 1) → Fin d → Fin (5 * M) :=
      fun t i => ⟨kf t i, by have := hkfN t i; have := hN5 i; omega⟩
    refine ⟨some (Nf, uf, yf), v₀, v, ?_, ?_, ?_⟩
    · intro y
      rw [hS y, hPeq]
      rfl
    · intro t
      have h1 : (fun i => (uf t i).val) = kf t := by funext i; rfl
      rw [h1, evalLin_liftVec, ← hyfeq t]
      simp
    · intro k hkN hy
      have hmemU : liftVec k ∈ U := ⟨k, hkN, hy, rfl⟩
      have hmemSpan : liftVec k ∈ Submodule.span ℚ U := Submodule.subset_span hmemU
      rw [← hBspan, ← hgrange] at hmemSpan
      have hreq : Set.range (fun t : Fin (d + 1) => liftVec (fun i => (uf t i).val)) =
          Set.range (fun t : Fin (d + 1) => (g t : Option (Fin d) → ℚ)) := by
        ext w
        simp only [Set.mem_range]
        constructor <;> rintro ⟨t, rfl⟩
        · exact ⟨t, by simpa [uf] using hge t⟩
        · exact ⟨t, by simpa [uf] using (hge t).symm⟩
      rw [hreq]
      exact hmemSpan
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    exact ⟨none, hSne⟩

open Classical in
noncomputable def decodeOne (d M : ℕ) (c : GapCode d M) : Finset (Fin M) :=
  if h : ∃ S, Encodes d M c S then h.choose else ∅

open Classical in
lemma decodeOne_eq {d M : ℕ} {c : GapCode d M} {S : Finset (Fin M)}
    (h : Encodes d M c S) : decodeOne d M c = S := by
  have hex : ∃ S', Encodes d M c S' := ⟨S, h⟩
  dsimp [decodeOne]
  rw [dif_pos hex]
  exact encodes_unique hex.choose_spec h

noncomputable def decodeStruct (d M : ℕ) (cs : Fin d → GapCode d M) : Finset (Fin M) :=
  Finset.univ.biUnion (fun j => decodeOne d M (cs j))

lemma exists_code_of_isStructured {d M : ℕ} (hM : 1 ≤ M) {A' : Finset ℤ}
    (hstr : IsStructured d (A' : Set ℤ)) (hcard : A'.card ≤ 5 * M) :
    ∃ cs : Fin d → GapCode d M,
      Finset.univ.filter (fun y : Fin M => ((10 * M + y.val : ℕ) : ℤ) ∈ A') =
        decodeStruct d M cs := by
  classical
  rcases hstr with ⟨k, hk, P, hP, hU⟩
  have hsub : ∀ j : Fin k, P j ⊆ (A' : Set ℤ) := by
    intro j x hx
    rw [hU]
    exact Set.mem_iUnion.mpr ⟨j, hx⟩
  have hcode : ∀ j : Fin k, ∃ c : GapCode d M,
      Encodes d M c (Finset.univ.filter (fun y : Fin M => ((10 * M + y.val : ℕ) : ℤ) ∈ P j)) :=
    fun j => exists_encodes_of_isGAP hM (hP j) (hsub j) hcard _
      (fun y => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])
  choose cf hcf using hcode
  let cs : Fin d → GapCode d M := fun j =>
    if hj : j.val < k then cf ⟨j.val, hj⟩ else none
  refine ⟨cs, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decodeStruct, Finset.mem_biUnion]
  constructor
  · intro hy
    have hy' : ((10 * M + y.val : ℕ) : ℤ) ∈ (A' : Set ℤ) := hy
    rw [hU, Set.mem_iUnion] at hy'
    obtain ⟨j, hj⟩ := hy'
    refine ⟨⟨j.val, by omega⟩, ?_⟩
    have hcsj : cs ⟨j.val, by omega⟩ = cf j := by
      simp only [cs, dif_pos j.isLt]
    rw [hcsj, decodeOne_eq (hcf j)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  · rintro ⟨j, hj⟩
    dsimp [cs] at hj
    split_ifs at hj with hjk
    · rw [decodeOne_eq (hcf ⟨j.val, hjk⟩)] at hj
      have hyP := (Finset.mem_filter.mp hj).2
      exact hsub ⟨j.val, hjk⟩ hyP
    · have hnone : decodeOne d M (none : GapCode d M) = ∅ := decodeOne_eq rfl
      rw [hnone] at hj
      exact absurd hj (Finset.notMem_empty y)

def baseSet (M : ℕ) : Finset ℤ :=
  (Finset.range M).image (fun x : ℕ => (x : ℤ))

def layerOne (M : ℕ) (S₀ : Finset ℕ) : Finset ℕ :=
  insert 0 (insert (M - 1) S₀)

def setA (M : ℕ) (S₀ : Finset ℕ) : Finset ℤ :=
  baseSet M ∪ (layerOne M S₀).image (fun x : ℕ => ((10 * M + x : ℕ) : ℤ))

lemma card_setA {M r : ℕ} (hM : 4 ≤ M) {S₀ : Finset ℕ}
    (hS₀ : S₀ ⊆ Finset.Icc 1 (M - 2)) (hcard : S₀.card = r) :
    (setA M S₀).card = M + (r + 2) := by
  have h0 : 0 ∉ S₀ := by
    intro h
    have := Finset.mem_Icc.mp (hS₀ h)
    omega
  have hM1 : M - 1 ∉ S₀ := by
    intro h
    have := Finset.mem_Icc.mp (hS₀ h)
    omega
  have hLcard : (layerOne M S₀).card = r + 2 := by
    unfold layerOne
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hM1, hcard]
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, h0⟩
  have hbase : (baseSet M).card = M := by
    unfold baseSet
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have himg : ((layerOne M S₀).image (fun x : ℕ => ((10 * M + x : ℕ) : ℤ))).card = r + 2 := by
    rw [Finset.card_image_of_injective]
    · exact hLcard
    · intro x y hxy
      have := Int.ofNat.inj hxy
      omega
  have hdisj : Disjoint (baseSet M)
      ((layerOne M S₀).image (fun x : ℕ => ((10 * M + x : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, _, hy⟩
    have hxlt := Finset.mem_range.mp hx
    have hxy := Int.ofNat.inj hy
    omega
  unfold setA
  rw [Finset.card_union_of_disjoint hdisj, hbase, himg]

lemma mem_layerOne_lt {M : ℕ} (hM : 4 ≤ M) {S₀ : Finset ℕ}
    (hS₀ : S₀ ⊆ Finset.Icc 1 (M - 2)) {x : ℕ} (hx : x ∈ layerOne M S₀) : x < M := by
  unfold layerOne at hx
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · omega
  · omega
  · have := Finset.mem_Icc.mp (hS₀ hx)
    omega

lemma card_sumset_setA_le {M r : ℕ} (hM : 4 ≤ M) {S₀ : Finset ℕ}
    (hS₀ : S₀ ⊆ Finset.Icc 1 (M - 2)) (hcard : S₀.card = r) :
    (Finset.image₂ (· + ·) (setA M S₀) (setA M S₀)).card ≤
      2 * M - 1 + (2 * M - 1) + (r + 2) * (r + 2) := by
  let L0 : Finset ℤ := (Finset.range (2 * M - 1)).image (fun x : ℕ => (x : ℤ))
  let L1 : Finset ℤ := (Finset.range (2 * M - 1)).image (fun x : ℕ => ((10 * M + x : ℕ) : ℤ))
  let P1 : Finset ℤ := (layerOne M S₀).image (fun x : ℕ => ((10 * M + x : ℕ) : ℤ))
  let L2 : Finset ℤ := Finset.image₂ (· + ·) P1 P1
  have hsub : Finset.image₂ (· + ·) (setA M S₀) (setA M S₀) ⊆ L0 ∪ L1 ∪ L2 := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hz
    unfold setA at ha hb
    rcases Finset.mem_union.mp ha with ha0 | ha1 <;> rcases Finset.mem_union.mp hb with hb0 | hb1
    · rcases Finset.mem_image.mp ha0 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb0 with ⟨y, hy, rfl⟩
      have hx' := Finset.mem_range.mp hx
      have hy' := Finset.mem_range.mp hy
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨x + y, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
    · rcases Finset.mem_image.mp ha0 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb1 with ⟨y, hy, rfl⟩
      have hx' := Finset.mem_range.mp hx
      have hy' := mem_layerOne_lt hM hS₀ hy
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x + y, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
    · rcases Finset.mem_image.mp ha1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb0 with ⟨y, hy, rfl⟩
      have hx' := mem_layerOne_lt hM hS₀ hx
      have hy' := Finset.mem_range.mp hy
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x + y, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image₂.mpr ⟨a, ha1, b, hb1, rfl⟩
  have hL0 : L0.card ≤ 2 * M - 1 := by
    calc L0.card ≤ (Finset.range (2 * M - 1)).card := Finset.card_image_le
      _ = 2 * M - 1 := Finset.card_range _
  have hL1 : L1.card ≤ 2 * M - 1 := by
    calc L1.card ≤ (Finset.range (2 * M - 1)).card := Finset.card_image_le
      _ = 2 * M - 1 := Finset.card_range _
  have hP1 : P1.card ≤ r + 2 := by
    calc P1.card ≤ (layerOne M S₀).card := Finset.card_image_le
      _ ≤ r + 2 := by
        unfold layerOne
        calc (insert 0 (insert (M - 1) S₀)).card
            ≤ (insert (M - 1) S₀).card + 1 := Finset.card_insert_le _ _
          _ ≤ (S₀.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = r + 2 := by omega
  have hL2 : L2.card ≤ (r + 2) * (r + 2) := by
    calc L2.card ≤ P1.card * P1.card := Finset.card_image₂_le _ _ _
      _ ≤ (r + 2) * (r + 2) := Nat.mul_le_mul hP1 hP1
  calc (Finset.image₂ (· + ·) (setA M S₀) (setA M S₀)).card
      ≤ (L0 ∪ L1 ∪ L2).card := Finset.card_le_card hsub
    _ ≤ (L0 ∪ L1).card + L2.card := Finset.card_union_le _ _
    _ ≤ L0.card + L1.card + L2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * M - 1 + (2 * M - 1) + (r + 2) * (r + 2) := by omega

lemma lower_sumset_cover {M : ℕ} (hM : 4 ≤ M) {S₀ : Finset ℕ}
    {A' B' : Finset ℤ} (hA : setA M S₀ ⊆ A') (hB : setA M S₀ ⊆ B') :
    (2 * M - 1) + (2 * M - 1) +
      (Finset.univ.filter (fun y : Fin M => ((10 * M + y.val : ℕ) : ℤ) ∈ A')).card ≤
      (Finset.image₂ (· + ·) A' B').card := by
  let L0 : Finset ℤ := (Finset.range (2 * M - 1)).image (fun x : ℕ => (x : ℤ))
  let L1 : Finset ℤ := (Finset.range (2 * M - 1)).image (fun x : ℕ => ((10 * M + x : ℕ) : ℤ))
  let sl : Finset (Fin M) := Finset.univ.filter (fun y : Fin M => ((10 * M + y.val : ℕ) : ℤ) ∈ A')
  let L2 : Finset ℤ := sl.image (fun y : Fin M => ((20 * M + y.val : ℕ) : ℤ))
  have hbaseA : ∀ x : ℕ, x < M → (x : ℤ) ∈ A' := fun x hx =>
    hA (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩))
  have hbaseB : ∀ x : ℕ, x < M → (x : ℤ) ∈ B' := fun x hx =>
    hB (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩))
  have hT0B : ((10 * M : ℕ) : ℤ) ∈ B' := by
    apply hB
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
    simp [layerOne]
  have hTM1B : ((10 * M + (M - 1) : ℕ) : ℤ) ∈ B' := by
    apply hB
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨M - 1, ?_, rfl⟩
    simp [layerOne]
  have hL0sub : L0 ⊆ Finset.image₂ (· + ·) A' B' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have htlt := Finset.mem_range.mp ht
    by_cases htm : t < M
    · exact Finset.mem_image₂.mpr ⟨(t : ℤ), hbaseA t htm, (0 : ℤ), hbaseB 0 (by omega), by simp⟩
    · refine Finset.mem_image₂.mpr
        ⟨((M - 1 : ℕ) : ℤ), hbaseA (M - 1) (by omega),
         ((t - (M - 1) : ℕ) : ℤ), hbaseB (t - (M - 1)) (by omega), ?_⟩
      omega
  have hL1sub : L1 ⊆ Finset.image₂ (· + ·) A' B' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have htlt := Finset.mem_range.mp ht
    by_cases htm : t < M
    · refine Finset.mem_image₂.mpr ⟨(t : ℤ), hbaseA t htm, ((10 * M : ℕ) : ℤ), hT0B, ?_⟩
      push_cast; ring
    · refine Finset.mem_image₂.mpr
        ⟨((t - (M - 1) : ℕ) : ℤ), hbaseA (t - (M - 1)) (by omega),
         ((10 * M + (M - 1) : ℕ) : ℤ), hTM1B, ?_⟩
      omega
  have hL2sub : L2 ⊆ Finset.image₂ (· + ·) A' B' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hyA : ((10 * M + y.val : ℕ) : ℤ) ∈ A' := (Finset.mem_filter.mp hy).2
    refine Finset.mem_image₂.mpr ⟨((10 * M + y.val : ℕ) : ℤ), hyA, ((10 * M : ℕ) : ℤ), hT0B, ?_⟩
    push_cast; ring
  have hsub : L0 ∪ L1 ∪ L2 ⊆ Finset.image₂ (· + ·) A' B' :=
    Finset.union_subset (Finset.union_subset hL0sub hL1sub) hL2sub
  have hd01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨y, _, hy⟩
    have hx' := Finset.mem_range.mp hx
    have hxy := Int.ofNat.inj hy
    omega
  have hd012 : Disjoint (L0 ∪ L1) L2 := by
    rw [Finset.disjoint_left]
    intro z hz01 hz2
    rcases Finset.mem_image.mp hz2 with ⟨y, _, rfl⟩
    rcases Finset.mem_union.mp hz01 with hz0 | hz1
    · rcases Finset.mem_image.mp hz0 with ⟨x, hx, hx'⟩
      have hxlt := Finset.mem_range.mp hx
      have hxy := Int.ofNat.inj hx'
      omega
    · rcases Finset.mem_image.mp hz1 with ⟨x, hx, hx'⟩
      have hxlt := Finset.mem_range.mp hx
      have hxy := Int.ofNat.inj hx'
      omega
  have hc0 : L0.card = 2 * M - 1 := by
    dsimp only [L0]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hc1 : L1.card = 2 * M - 1 := by
    dsimp only [L1]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by have := Int.ofNat.inj h; omega),
      Finset.card_range]
  have hc2 : L2.card = sl.card := by
    dsimp only [L2]
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := Int.ofNat.inj h
      exact Fin.ext (by omega))]
  calc (2 * M - 1) + (2 * M - 1) + sl.card
      = L0.card + L1.card + L2.card := by rw [hc0, hc1, hc2]
    _ = (L0 ∪ L1).card + L2.card := by rw [Finset.card_union_of_disjoint hd01]
    _ = (L0 ∪ L1 ∪ L2).card := by rw [Finset.card_union_of_disjoint hd012]
    _ ≤ (Finset.image₂ (· + ·) A' B').card := Finset.card_le_card hsub

lemma card_le_sumset_of_zero_mem {A' B' : Finset ℤ} (h0 : (0 : ℤ) ∈ B') :
    A'.card ≤ (Finset.image₂ (· + ·) A' B').card := by
  have hsub : A' ⊆ Finset.image₂ (· + ·) A' B' := by
    intro a ha
    exact Finset.mem_image₂.mpr ⟨a, ha, 0, h0, add_zero a⟩
  exact Finset.card_le_card hsub

end OMA.P_mo_385079_c3

open OMA.S_mo_385079_c3 OMA.P_mo_385079_c3 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385079_c3.main) := by
  classical
  intro h
  obtain ⟨d, hd⟩ := h ℤ (41 / 10) (1 / 10) (by norm_num) (by norm_num)
  let E : ℕ := d * (d * d + 3 * d + 2)
  obtain ⟨r, hr10, hgrowth⟩ := exists_r_large E
  let k : ℕ := r + 2
  let M : ℕ := 10 * k ^ 2
  have hM4 : 4 ≤ M := by
    dsimp [M, k]
    nlinarith
  have hM1 : 1 ≤ M := by omega
  let smallCovers : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin d → GapCode d M)).image (decodeStruct d M)).filter
      (fun S => S.card ≤ M / 4)
  have hcov_card : smallCovers.card < 2 ^ r := by
    have h1 : smallCovers.card ≤ Fintype.card (Fin d → GapCode d M) := by
      calc smallCovers.card
          ≤ ((Finset.univ : Finset (Fin d → GapCode d M)).image (decodeStruct d M)).card :=
            Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Fin d → GapCode d M)).card := Finset.card_image_le
        _ = Fintype.card (Fin d → GapCode d M) := Finset.card_univ
    have h2 : Fintype.card (Fin d → GapCode d M) ≤ (6 * M) ^ E := by
      rw [Fintype.card_fun, Fintype.card_fin]
      calc (Fintype.card (GapCode d M)) ^ d
          ≤ ((6 * M) ^ (d * d + 3 * d + 2)) ^ d :=
            Nat.pow_le_pow_left (card_gapCode_le d M hM1) d
        _ = (6 * M) ^ E := by rw [← pow_mul]; dsimp [E]; ring_nf
    have h3 : 6 * M = 60 * (r + 2) ^ 2 := by dsimp [M, k]; ring
    rw [h3] at h2
    omega
  let toNat : Finset (Fin M) → Finset ℕ := fun S => S.image Fin.val
  have hcover_all :
      (Finset.Icc 1 (M - 2)).powersetCard r ⊆
        smallCovers.biUnion (fun S => (toNat S).powersetCard r) := by
    intro S₀ hS₀mem
    rw [Finset.mem_powersetCard] at hS₀mem
    obtain ⟨hS₀sub, hS₀card⟩ := hS₀mem
    have hAcard : (setA M S₀).card = M + k := card_setA hM4 hS₀sub hS₀card
    have hsum_le : ((Finset.image₂ (· + ·) (setA M S₀) (setA M S₀)).card : ℝ) ≤
        41 / 10 * ((setA M S₀).card : ℝ) := by
      have hnat := card_sumset_setA_le hM4 hS₀sub hS₀card
      have hnat2 : 10 * (Finset.image₂ (· + ·) (setA M S₀) (setA M S₀)).card ≤ 41 * (M + k) := by
        have hkk : (r + 2) * (r + 2) = k ^ 2 := by dsimp [k]; ring
        have hMdef : M = 10 * k ^ 2 := rfl
        omega
      rw [hAcard]
      have hcast : (10 : ℝ) * ((Finset.image₂ (· + ·) (setA M S₀) (setA M S₀)).card : ℝ) ≤
          41 * ((M + k : ℕ) : ℝ) := by exact_mod_cast hnat2
      linarith
    obtain ⟨A', B', hAsub, hBsub, hAstr, -, hABle⟩ := hd (setA M S₀) (setA M S₀) rfl hsum_le
    rw [hAcard] at hABle
    have hABnat : 10 * (Finset.image₂ (· + ·) A' B').card ≤ 42 * (M + k) := by
      have hreal : (10 : ℝ) * ((Finset.image₂ (· + ·) A' B').card : ℝ) ≤
          42 * ((M + k : ℕ) : ℝ) := by
        linarith
      exact_mod_cast hreal
    have h0B : (0 : ℤ) ∈ B' := hBsub (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩))
    have hA'le : A'.card ≤ 5 * M := by
      have h1 := card_le_sumset_of_zero_mem (A' := A') h0B
      have hk12 : 12 ≤ k := by dsimp [k]; omega
      have hMdef : M = 10 * k ^ 2 := rfl
      have h2 : 42 * k ≤ 8 * M := by nlinarith only [hk12, hMdef]
      omega
    let sl : Finset (Fin M) :=
      Finset.univ.filter (fun y : Fin M => ((10 * M + y.val : ℕ) : ℤ) ∈ A')
    have hsl_card : sl.card ≤ M / 4 := by
      have hlow : (2 * M - 1) + (2 * M - 1) + sl.card ≤ (Finset.image₂ (· + ·) A' B').card :=
        lower_sumset_cover hM4 hAsub hBsub
      have hk12 : 12 ≤ k := by dsimp [k]; omega
      have hMdef : M = 10 * k ^ 2 := rfl
      have hbound : 168 * k + 80 ≤ 2 * M := by nlinarith only [hk12, hMdef]
      omega
    obtain ⟨cs, hcs⟩ := exists_code_of_isStructured hM1 hAstr hA'le
    have hsl_in : sl ∈ smallCovers := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨cs, Finset.mem_univ cs, hcs.symm⟩,
        hsl_card⟩
    refine Finset.mem_biUnion.mpr ⟨sl, hsl_in, Finset.mem_powersetCard.mpr ⟨?_, hS₀card⟩⟩
    intro x hx
    have hxlt : x < M := by
      have := Finset.mem_Icc.mp (hS₀sub hx)
      omega
    refine Finset.mem_image.mpr ⟨⟨x, hxlt⟩, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply hAsub
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    simp [layerOne, hx]
  have hcard_ineq := Finset.card_le_card hcover_all
  rw [Finset.card_powersetCard, Nat.card_Icc] at hcard_ineq
  have hIcc : M - 2 + 1 - 1 = M - 2 := by omega
  rw [hIcc] at hcard_ineq
  have hrhs : (smallCovers.biUnion (fun S => (toNat S).powersetCard r)).card ≤
      smallCovers.card * (M / 4).choose r := by
    calc (smallCovers.biUnion (fun S => (toNat S).powersetCard r)).card
        ≤ ∑ S ∈ smallCovers, ((toNat S).powersetCard r).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ smallCovers, (M / 4).choose r := by
        apply Finset.sum_le_sum
        intro S hS
        rw [Finset.card_powersetCard]
        have hSc : S.card ≤ M / 4 := (Finset.mem_filter.mp hS).2
        have htoNat : (toNat S).card ≤ M / 4 := by
          calc (toNat S).card ≤ S.card := Finset.card_image_le
            _ ≤ M / 4 := hSc
        exact Nat.choose_le_choose r htoNat
      _ = smallCovers.card * (M / 4).choose r := by rw [Finset.sum_const, smul_eq_mul]
  have hchoose_pos : 0 < (M / 4).choose r := by
    apply Nat.choose_pos
    have hkdef : k = r + 2 := rfl
    have hMdef : M = 10 * k ^ 2 := rfl
    have h4r : 4 * r ≤ M := by nlinarith only [hr10, hkdef, hMdef]
    omega
  have h2mul : 2 * (M / 4) ≤ M - 2 := by omega
  have hbinom := two_pow_mul_choose_le h2mul r
  have hstrict : smallCovers.card * (M / 4).choose r < 2 ^ r * (M / 4).choose r :=
    Nat.mul_lt_mul_of_pos_right hcov_card hchoose_pos
  omega
