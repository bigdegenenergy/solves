import OMAStatements.S_mo_233553_c3

/-!
Proof of `OMA.S_mo_233553_c3.main`.

Adapts the `feasible` and `Nat.findGreatest` encoding from `mo-233553-c2` and
proves all optimality relations for truly optimal binary linear codes via
puncturing, shortening, overall parity-check extension, the Hamming
sphere-packing bound, shortened Hamming parity-check constructions, and an
exact Hamming weight calculation for `G_n = (I_n | A(K_n))`.
-/

namespace OMA.P_mo_233553_c3

open OMA.S_mo_233553_c3

section ZMod2Helpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  fin_cases a
  · change (0 : ZMod 2) ≠ 0 ↔ (0 : ZMod 2) = 1
    decide
  · change (1 : ZMod 2) ≠ 0 ↔ (1 : ZMod 2) = 1
    decide

private lemma zmod2_one_add_ne_zero_iff (a : ZMod 2) : (1 : ZMod 2) + a ≠ 0 ↔ a = 0 := by
  fin_cases a
  · change (1 : ZMod 2) + 0 ≠ 0 ↔ (0 : ZMod 2) = 0
    decide
  · change (1 : ZMod 2) + 1 ≠ 0 ↔ (1 : ZMod 2) = 0
    decide

private lemma zmod2_cast_nat_ne_zero_of_odd {d : ℕ} (hd : Odd d) : (d : ZMod 2) ≠ 0 := by
  rcases hd with ⟨k, rfl⟩
  have h : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [h]
  decide

end ZMod2Helpers

section HammingWeight

private lemma hammingWeight_le {n : ℕ} (x : Fin n → ZMod 2) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter (fun i => x i ≠ 0)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

private lemma hammingWeight_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x = 0 ↔ x = 0 := by
  unfold hammingWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    exact not_not.mp (h (Finset.mem_univ i))
  · intro h i _
    simp [h]

private lemma hammingWeight_pos {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    1 ≤ hammingWeight x := by
  have h0 : hammingWeight x ≠ 0 := by
    intro h
    exact hx ((hammingWeight_eq_zero_iff x).mp h)
  omega

private lemma hammingWeight_add_le {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  have hsub :
      Finset.univ.filter (fun i => (x + y) i ≠ 0) ⊆
      Finset.univ.filter (fun i => x i ≠ 0) ∪ Finset.univ.filter (fun i => y i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    exact hi (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma hammingWeight_sub_le {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingWeight (x - y) ≤ hammingWeight x + hammingWeight y := by
  have hxy : x - y = x + y := by
    funext i
    exact zmod2_sub_eq_add (x i) (y i)
  rw [hxy]
  exact hammingWeight_add_le x y

private lemma sum_eq_cast_hammingWeight {n : ℕ} (x : Fin n → ZMod 2) :
    (∑ i : Fin n, x i) = (hammingWeight x : ZMod 2) := by
  unfold hammingWeight
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => x i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hone : ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), x i =
      ∑ _i ∈ Finset.univ.filter (fun i => x i ≠ 0), (1 : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (zmod2_ne_zero_iff (x i)).mp hi
  rw [hzero, add_zero, hone, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma hammingWeight_snoc {n : ℕ} (x : Fin n → ZMod 2) (b : ZMod 2) :
    hammingWeight (Fin.snoc x b) = hammingWeight x + (if b ≠ 0 then 1 else 0) := by
  let y : Fin (n + 1) → ZMod 2 := Fin.snoc x b
  change hammingWeight y = hammingWeight x + (if b ≠ 0 then 1 else 0)
  unfold hammingWeight
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map (Fin.castSuccEmb (n := n))) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and,
      Fin.castSuccEmb_apply, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
  rw [huniv]
  have hmem : Fin.last n ∉ Finset.univ.map (Fin.castSuccEmb (n := n)) := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply, not_exists]
    intro i hi
    have hval := congrArg Fin.val hi
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    omega
  rw [Finset.filter_insert]
  have hylast : y (Fin.last n) = b := by simp [y]
  have hycast : ∀ i : Fin n, y i.castSucc = x i := fun i => by simp [y]
  rw [hylast]
  have hfilt :
      (Finset.univ.map (Fin.castSuccEmb (n := n))).filter (fun i => y i ≠ 0) =
      (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).map (Fin.castSuccEmb (n := n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      refine ⟨i, ?_, rfl⟩
      rwa [← hycast i]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rwa [hycast i]
  have hnotmem :
      Fin.last n ∉ (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).map (Fin.castSuccEmb (n := n)) := by
    intro h
    exact hmem (Finset.map_subset_map.mpr (Finset.filter_subset _ _) h)
  rw [hfilt]
  split_ifs with hb
  · rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  · rw [Finset.card_map, add_zero]

private lemma hammingWeight_snoc_alt {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    hammingWeight x =
      hammingWeight (fun i : Fin n => x i.castSucc) + (if x (Fin.last n) ≠ 0 then 1 else 0) := by
  have hx : x = Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  conv_lhs => rw [hx]
  exact hammingWeight_snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n))

end HammingWeight

section BasicFeasible

private lemma exists_subcode_finrank {n k j : ℕ} (C : BinaryCode n)
    (hC : Module.finrank (ZMod 2) C = k) (hj : j ≤ k) :
    ∃ D : BinaryCode n, D ≤ C ∧ Module.finrank (ZMod 2) D = j := by
  let b : Module.Basis (Fin k) (ZMod 2) C := Module.finBasisOfFinrankEq (ZMod 2) C hC
  let f : Fin j → (Fin n → ZMod 2) := fun i => (b (Fin.castLE hj i)).1
  have hf_li : LinearIndependent (ZMod 2) f := by
    have h1 : LinearIndependent (ZMod 2) (fun i : Fin j => b (Fin.castLE hj i)) :=
      b.linearIndependent.comp (Fin.castLE hj) (Fin.castLE_injective hj)
    exact h1.map' C.subtype C.ker_subtype
  refine ⟨Submodule.span (ZMod 2) (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hj i)).2
  · rw [finrank_span_eq_card hf_li, Fintype.card_fin]

private lemma feasible_k_le_n {n k d : ℕ} (h : feasible n k d) : k ≤ n := by
  rcases h with ⟨C, hC, _⟩
  calc k = Module.finrank (ZMod 2) C := hC.symm
    _ ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le C
    _ = n := Module.finrank_fin_fun (ZMod 2)

private lemma feasible_d_le_n {n k d : ℕ} (hk : 1 ≤ k) (h : feasible n k d) : d ≤ n := by
  rcases h with ⟨C, hC, hdist⟩
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hC
    omega
  obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact (hdist x hxC hx0).trans (hammingWeight_le x)

private lemma feasible_mono_d {n k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : feasible n k d₂) :
    feasible n k d₁ := by
  rcases h with ⟨C, hC, hdist⟩
  exact ⟨C, hC, fun x hx hx0 => hd.trans (hdist x hx hx0)⟩

private lemma feasible_mono_k {n k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) (h : feasible n k₂ d) :
    feasible n k₁ d := by
  rcases h with ⟨C, hC, hdist⟩
  obtain ⟨D, hDC, hD⟩ := exists_subcode_finrank C hC hk
  exact ⟨D, hD, fun x hx hx0 => hdist x (hDC hx) hx0⟩

private lemma feasible_mono_n {n₁ n₂ k d : ℕ} (hn : n₁ ≤ n₂) (h : feasible n₁ k d) :
    feasible n₂ k d := by
  rcases h with ⟨C, hC, hdist⟩
  let pad : (Fin n₁ → ZMod 2) →ₗ[ZMod 2] (Fin n₂ → ZMod 2) :=
    { toFun := fun x i => if hi : i.val < n₁ then x ⟨i.val, hi⟩ else 0
      map_add' := fun x y => by
        funext i
        by_cases hi : i.val < n₁ <;> simp [hi]
      map_smul' := fun r x => by
        funext i
        by_cases hi : i.val < n₁ <;> simp [hi] }
  have hpad_inj : Function.Injective pad := by
    intro x y hxy
    funext i
    have hi := congrFun hxy (Fin.castLE hn i)
    simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castLE, i.isLt, ↓reduceDIte] at hi
    exact hi
  have hpad_wt : ∀ x : Fin n₁ → ZMod 2, hammingWeight (pad x) = hammingWeight x := by
    intro x
    unfold hammingWeight
    refine Finset.card_bij (fun i hi => ⟨i.val, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad, LinearMap.coe_mk,
        AddHom.coe_mk] at hi
      by_contra hlt
      simp [hlt] at hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad, LinearMap.coe_mk,
        AddHom.coe_mk] at hi ⊢
      split_ifs at hi with hlt
      · exact hi
      · exact False.elim (hi rfl)
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext (congrArg (Fin.val (n := n₁)) hEq)
    · intro j hj
      refine ⟨Fin.castLE hn j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad, LinearMap.coe_mk,
          AddHom.coe_mk, Fin.val_castLE, j.isLt, ↓reduceDIte]
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
      · ext
        simp
  refine ⟨C.map pad, ?_, ?_⟩
  · rw [← hC]
    exact (Submodule.equivMapOfInjective pad hpad_inj C).symm.finrank_eq
  · rintro _ ⟨x, hxC, rfl⟩ hx0
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx0
      exact hx0 rfl
    rw [hpad_wt x]
    exact hdist x hxC hx

private lemma feasible_one_d {n k : ℕ} (hk : k ≤ n) : feasible n k 1 := by
  have htop : Module.finrank (ZMod 2) (⊤ : BinaryCode n) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨D, _, hD⟩ := exists_subcode_finrank (⊤ : BinaryCode n) htop hk
  exact ⟨D, hD, fun _ _ hx0 => hammingWeight_pos hx0⟩

private lemma feasible_k_one {n d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ n) : feasible n 1 d := by
  let v : Fin n → ZMod 2 := fun _ => 1
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [v] at h0
  refine ⟨Submodule.span (ZMod 2) {v}, ?_, ?_⟩
  · exact finrank_span_singleton hv0
  · intro x hx hx0
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    have hr : r = 1 := by
      by_contra hr1
      have hr0 : r = 0 := by
        fin_cases r
        · rfl
        · exact False.elim (hr1 rfl)
      rw [hr0, zero_smul] at hx0
      exact hx0 rfl
    rw [hr, one_smul]
    have hwt : hammingWeight v = n := by
      unfold hammingWeight
      have hfilt : Finset.univ.filter (fun i : Fin n => v i ≠ 0) = Finset.univ := by
        ext i
        simp [v]
      rw [hfilt, Finset.card_fin]
    omega

private lemma feasible_kd {k d : ℕ} (hd : 1 ≤ d) : feasible (k * d) k d := by
  let rep : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k * d) → ZMod 2) :=
    { toFun := fun x i => x (finProdFinEquiv.symm i).1
      map_add' := fun x y => by funext i; rfl
      map_smul' := fun r x => by funext i; rfl }
  have hrep_inj : Function.Injective rep := by
    intro x y hxy
    funext a
    have h := congrFun hxy (finProdFinEquiv (a, ⟨0, hd⟩))
    simp only [rep, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at h
    exact h
  refine ⟨LinearMap.range rep, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hrep_inj, Module.finrank_fin_fun]
  · rintro _ ⟨x, rfl⟩ hx0
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx0
      exact hx0 rfl
    have ⟨a, ha⟩ : ∃ a : Fin k, x a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    unfold hammingWeight
    let f : Fin d ↪ Fin (k * d) :=
      ⟨fun b => finProdFinEquiv (a, b), fun b₁ b₂ h => by
        have h' := finProdFinEquiv.injective h
        exact congrArg Prod.snd h'⟩
    have hsub : Finset.univ.map f ⊆ Finset.univ.filter (fun i => rep x i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨b, rfl⟩
      have hfval : f b = finProdFinEquiv (a, b) := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfval, rep, LinearMap.coe_mk,
        AddHom.coe_mk, Equiv.symm_apply_apply]
      exact ha
    calc d = (Finset.univ : Finset (Fin d)).card := (Finset.card_fin d).symm
      _ = (Finset.univ.map f).card := (Finset.card_map f).symm
      _ ≤ (Finset.univ.filter (fun i => rep x i ≠ 0)).card := Finset.card_le_card hsub

end BasicFeasible

section CodingOperations

private lemma feasible_puncture {n k d : ℕ} (hd : 1 ≤ d)
    (h : feasible (n + 1) k (d + 1)) : feasible n k d := by
  rcases h with ⟨C, hC, hdist⟩
  let drop : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdrop_wt : ∀ x ∈ C, x ≠ 0 → d ≤ hammingWeight (drop x) := by
    intro x hxC hx0
    have h1 := hdist x hxC hx0
    have h2 := hammingWeight_snoc_alt x
    have h3 : (if x (Fin.last n) ≠ 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    change d ≤ hammingWeight (fun i : Fin n => x i.castSucc)
    omega
  let restr : C →ₗ[ZMod 2] (Fin n → ZMod 2) := drop.domRestrict C
  have hrestr_inj : Function.Injective restr := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hx1 : x.1 ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
    have hwt := hdrop_wt x.1 x.2 hx1
    have h0 : drop x.1 = 0 := hx
    rw [h0] at hwt
    have hzero : hammingWeight (0 : Fin n → ZMod 2) = 0 :=
      (hammingWeight_eq_zero_iff (0 : Fin n → ZMod 2)).mpr rfl
    omega
  refine ⟨LinearMap.range restr, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hrestr_inj, hC]
  · rintro _ ⟨x, rfl⟩ hx0
    have hx1 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero] at hx0
      exact hx0 rfl
    exact hdrop_wt x.1 x.2 hx1

private lemma feasible_shorten {n k d : ℕ} (h : feasible (n + 1) (k + 1) d) :
    feasible n k d := by
  rcases h with ⟨C, hC, hdist⟩
  let ev : C →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x.1 (Fin.last n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_le : k ≤ Module.finrank (ZMod 2) (LinearMap.ker ev) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    have hrange : Module.finrank (ZMod 2) (LinearMap.range ev) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range ev)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    omega
  let C0 : BinaryCode (n + 1) := (LinearMap.ker ev).map C.subtype
  have hC0_rank : Module.finrank (ZMod 2) C0 = Module.finrank (ZMod 2) (LinearMap.ker ev) :=
    (Submodule.equivMapOfInjective C.subtype Subtype.val_injective (LinearMap.ker ev)).symm.finrank_eq
  obtain ⟨D, hDC0, hD⟩ := exists_subcode_finrank C0 rfl (by omega : k ≤ Module.finrank (ZMod 2) C0)
  have hDC : D ≤ C := fun x hx => by
    rcases hDC0 hx with ⟨y, _, rfl⟩
    exact y.2
  have hDlast : ∀ x ∈ D, x (Fin.last n) = 0 := by
    intro x hx
    rcases hDC0 hx with ⟨y, hy, rfl⟩
    exact hy
  let drop : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdrop_wt : ∀ x ∈ D, hammingWeight (drop x) = hammingWeight x := by
    intro x hx
    have h1 := hammingWeight_snoc_alt x
    have h2 := hDlast x hx
    simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at h1
    exact h1.symm
  let restr : D →ₗ[ZMod 2] (Fin n → ZMod 2) := drop.domRestrict D
  have hrestr_inj : Function.Injective restr := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hwt : hammingWeight x.1 = 0 := by
      rw [← hdrop_wt x.1 x.2]
      exact (hammingWeight_eq_zero_iff (drop x.1)).mpr hx
    exact Subtype.ext ((hammingWeight_eq_zero_iff x.1).mp hwt)
  refine ⟨LinearMap.range restr, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hrestr_inj, hD]
  · rintro _ ⟨x, rfl⟩ hx0
    have hx1 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero] at hx0
      exact hx0 rfl
    change d ≤ hammingWeight (drop x.1)
    rw [hdrop_wt x.1 x.2]
    exact hdist x.1 (hDC x.2) hx1

private lemma feasible_parity_extend {n k d : ℕ} (hd : Odd d) (h : feasible n k d) :
    feasible (n + 1) k (d + 1) := by
  rcases h with ⟨C, hC, hdist⟩
  let ext : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
    { toFun := fun x => Fin.snoc x (∑ i : Fin n, x i)
      map_add' := fun x y => by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Finset.sum_add_distrib]
        · intro i
          simp
      map_smul' := fun r x => by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Finset.mul_sum]
        · intro i
          simp }
  have hext_inj : Function.Injective ext := by
    intro x y hxy
    funext i
    have hi := congrFun hxy i.castSucc
    simpa [ext] using hi
  refine ⟨C.map ext, ?_, ?_⟩
  · rw [← hC]
    exact (Submodule.equivMapOfInjective ext hext_inj C).symm.finrank_eq
  · rintro _ ⟨x, hxC, rfl⟩ hx0
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx0
      exact hx0 rfl
    have hge := hdist x hxC hx
    have hwt : hammingWeight (ext x) =
        hammingWeight x + (if (∑ i : Fin n, x i) ≠ 0 then 1 else 0) :=
      hammingWeight_snoc x (∑ i : Fin n, x i)
    rw [hwt]
    by_cases heq : hammingWeight x = d
    · have hsum : (∑ i : Fin n, x i) ≠ 0 := by
        rw [sum_eq_cast_hammingWeight, heq]
        exact zmod2_cast_nat_ne_zero_of_odd hd
      simp [heq, hsum]
    · omega

end CodingOperations

section OptimalSpecs

private lemma optD_feasible {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) : feasible n k (optD n k) := by
  classical
  unfold optD
  exact Nat.findGreatest_spec (m := 1) (by omega) (feasible_one_d hk)

private lemma optD_ge_one' {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) : 1 ≤ optD n k := by
  classical
  unfold optD
  exact Nat.le_findGreatest (by omega) (feasible_one_d hk)

private lemma optD_le_n (n k : ℕ) : optD n k ≤ n := by
  classical
  unfold optD
  exact Nat.findGreatest_le n

private lemma le_optD {n k d : ℕ} (hk1 : 1 ≤ k) (h : feasible n k d) : d ≤ optD n k := by
  classical
  unfold optD
  exact Nat.le_findGreatest (feasible_d_le_n hk1 h) h

private lemma optD_eq_iff {n k d : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    optD n k = d ↔ feasible n k d ∧ ¬ feasible n k (d + 1) := by
  constructor
  · rintro rfl
    refine ⟨optD_feasible hk1 hk, ?_⟩
    intro h
    have := le_optD hk1 h
    omega
  · rintro ⟨hf, hnf⟩
    have hle : d ≤ optD n k := le_optD hk1 hf
    have hge : optD n k ≤ d := by
      by_contra hlt
      exact hnf (feasible_mono_d (by omega) (optD_feasible hk1 hk))
    omega

private lemma optN_nonempty {k d : ℕ} (hd : 1 ≤ d) : {n : ℕ | feasible n k d}.Nonempty :=
  ⟨k * d, feasible_kd hd⟩

private lemma optN_feasible {k d : ℕ} (hd : 1 ≤ d) : feasible (optN k d) k d :=
  Nat.sInf_mem (optN_nonempty hd)

private lemma optN_le {n k d : ℕ} (h : feasible n k d) : optN k d ≤ n :=
  Nat.sInf_le h

private lemma optN_eq_iff {n k d : ℕ} (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) :
    optN k d = n ↔ feasible n k d ∧ ¬ feasible (n - 1) k d := by
  constructor
  · rintro rfl
    have hf := optN_feasible (k := k) hd1
    have hkn : k ≤ optN k d := feasible_k_le_n hf
    refine ⟨hf, ?_⟩
    intro hprev
    have := optN_le hprev
    omega
  · rintro ⟨hf, hnf⟩
    have hle : optN k d ≤ n := optN_le hf
    have hge : n ≤ optN k d := by
      by_contra hlt
      exact hnf (feasible_mono_n (by omega) (optN_feasible hd1))
    omega

private lemma optK_feasible {n d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ n) : feasible n (optK n d) d := by
  classical
  unfold optK
  exact Nat.findGreatest_spec (P := fun k => feasible n k d) (m := 1) (by omega)
    (feasible_k_one hd1 hd)

private lemma optK_ge_one {n d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ n) : 1 ≤ optK n d := by
  classical
  unfold optK
  exact Nat.le_findGreatest (by omega) (feasible_k_one hd1 hd)

private lemma optK_le_n (n d : ℕ) : optK n d ≤ n := by
  classical
  unfold optK
  exact Nat.findGreatest_le n

private lemma le_optK {n k d : ℕ} (h : feasible n k d) : k ≤ optK n d := by
  classical
  unfold optK
  exact Nat.le_findGreatest (feasible_k_le_n h) h

private lemma optK_eq_iff {n k d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ n) :
    optK n d = k ↔ feasible n k d ∧ ¬ feasible n (k + 1) d := by
  constructor
  · rintro rfl
    refine ⟨optK_feasible hd1 hd, ?_⟩
    intro h
    have := le_optK h
    omega
  · rintro ⟨hf, hnf⟩
    have hle : k ≤ optK n d := le_optK hf
    have hge : optK n d ≤ k := by
      by_contra hlt
      exact hnf (feasible_mono_k (by omega) (optK_feasible hd1 hd))
    omega

end OptimalSpecs

section Part1Proofs

private lemma part1a :
    ∀ n k d : ℕ, 1 ≤ k → 1 ≤ d → optN k d = n →
      optD n k = d ∧ optK n d = k := by
  intro n k d hk1 hd1 hn
  rw [optN_eq_iff hk1 hd1] at hn
  rcases hn with ⟨hf, hnf⟩
  have hkn : k ≤ n := feasible_k_le_n hf
  have hdn : d ≤ n := feasible_d_le_n hk1 hf
  have hn1 : 1 ≤ n := by omega
  have hns : (n - 1) + 1 = n := by omega
  constructor
  · rw [optD_eq_iff hk1 hkn]
    refine ⟨hf, ?_⟩
    intro hfp
    rw [← hns] at hfp
    exact hnf (feasible_puncture hd1 hfp)
  · rw [optK_eq_iff hd1 hdn]
    refine ⟨hf, ?_⟩
    intro hfk
    rw [← hns] at hfk
    exact hnf (feasible_shorten hfk)

private lemma part1b :
    ∀ n k d : ℕ, 1 ≤ k → k ≤ n → optD n k = d →
      1 ≤ d ∧ d ≤ n ∧
      (Odd d → optN k d = n ∧ optK n d = k) ∧
      (optN k d = n ↔ n = k ∨ optD (n - 1) k < d) ∧
      (optK n d = k ↔ k = n ∨ optD n (k + 1) < d) := by
  intro n k d hk1 hkn hd_eq
  have hd1 : 1 ≤ d := hd_eq ▸ optD_ge_one' hk1 hkn
  have hdn : d ≤ n := hd_eq ▸ optD_le_n n k
  have ⟨hf, hnf⟩ := (optD_eq_iff hk1 hkn).mp hd_eq
  refine ⟨hd1, hdn, ?_, ?_, ?_⟩
  · intro hodd
    have hoptN : optN k d = n := by
      rw [optN_eq_iff hk1 hd1]
      refine ⟨hf, ?_⟩
      intro hprev
      have hns : (n - 1) + 1 = n := by omega
      have hnext := feasible_parity_extend hodd hprev
      rw [hns] at hnext
      exact hnf hnext
    exact ⟨hoptN, (part1a n k d hk1 hd1 hoptN).2⟩
  · rw [optN_eq_iff hk1 hd1]
    constructor
    · rintro ⟨_, hprev⟩
      by_cases hnk : n = k
      · exact Or.inl hnk
      · right
        have hkn1 : k ≤ n - 1 := by omega
        by_contra hge
        exact hprev (feasible_mono_d (by omega) (optD_feasible hk1 hkn1))
    · intro hdisj
      refine ⟨hf, ?_⟩
      intro hprev
      rcases hdisj with rfl | hlt
      · have := feasible_k_le_n hprev
        omega
      · have := le_optD hk1 hprev
        omega
  · rw [optK_eq_iff hd1 hdn]
    constructor
    · rintro ⟨_, hnext⟩
      by_cases hkn' : k = n
      · exact Or.inl hkn'
      · right
        have hk1n : k + 1 ≤ n := by omega
        by_contra hge
        exact hnext (feasible_mono_d (by omega) (optD_feasible (by omega) hk1n))
    · intro hdisj
      refine ⟨hf, ?_⟩
      intro hnext
      rcases hdisj with rfl | hlt
      · have := feasible_k_le_n hnext
        omega
      · have := le_optD (by omega) hnext
        omega

private lemma part1c :
    ∀ n k d : ℕ, 1 ≤ d → d ≤ n → optK n d = k →
      1 ≤ k ∧ k ≤ n ∧
      (optN k d = n ↔ n = d ∨ optK (n - 1) d < k) ∧
      (optD n k = d ↔ d = n ∨ optK n (d + 1) < k) := by
  intro n k d hd1 hdn hk_eq
  have hk1 : 1 ≤ k := hk_eq ▸ optK_ge_one hd1 hdn
  have hkn : k ≤ n := hk_eq ▸ optK_le_n n d
  have ⟨hf, hnf⟩ := (optK_eq_iff hd1 hdn).mp hk_eq
  refine ⟨hk1, hkn, ?_, ?_⟩
  · rw [optN_eq_iff hk1 hd1]
    constructor
    · rintro ⟨_, hprev⟩
      by_cases hnd : n = d
      · exact Or.inl hnd
      · right
        have hdn1 : d ≤ n - 1 := by omega
        by_contra hge
        exact hprev (feasible_mono_k (by omega) (optK_feasible hd1 hdn1))
    · intro hdisj
      refine ⟨hf, ?_⟩
      intro hprev
      rcases hdisj with rfl | hlt
      · have := feasible_d_le_n hk1 hprev
        omega
      · have := le_optK hprev
        omega
  · rw [optD_eq_iff hk1 hkn]
    constructor
    · rintro ⟨_, hnext⟩
      by_cases hdn' : d = n
      · exact Or.inl hdn'
      · right
        have hd1n : d + 1 ≤ n := by omega
        by_contra hge
        exact hnext (feasible_mono_k (by omega) (optK_feasible (by omega) hd1n))
    · intro hdisj
      refine ⟨hf, ?_⟩
      intro hnext
      rcases hdisj with rfl | hlt
      · have := feasible_d_le_n hk1 hnext
        omega
      · have := le_optK hnext
        omega

end Part1Proofs

section SpherePackingAndConstructions

private def hammingBall (n t : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun e => hammingWeight e ≤ t)

private lemma sphere_packing {n k t : ℕ} (h : feasible n k (2 * t + 1)) :
    2 ^ k * (hammingBall n t).card ≤ 2 ^ n := by
  classical
  rcases h with ⟨C, hC, hdist⟩
  let f : C × hammingBall n t → (Fin n → ZMod 2) := fun p => p.1.1 + p.2.1
  have hf : Function.Injective f := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨e₁, he₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨e₂, he₂⟩⟩ hEq
    have hdiff : c₁ - c₂ = e₂ - e₁ := by
      have h1 : c₁ + e₁ = c₂ + e₂ := hEq
      have h2 : (c₁ + e₁) - c₂ - e₁ = (c₂ + e₂) - c₂ - e₁ := by rw [h1]
      abel_nf at h2 ⊢
      exact h2
    have hwt : hammingWeight (c₁ - c₂) ≤ 2 * t := by
      rw [hdiff]
      have he₁' : hammingWeight e₁ ≤ t := (Finset.mem_filter.mp he₁).2
      have he₂' : hammingWeight e₂ ≤ t := (Finset.mem_filter.mp he₂).2
      have := hammingWeight_sub_le e₂ e₁
      omega
    have hcz : c₁ - c₂ = 0 := by
      by_contra hne
      have := hdist (c₁ - c₂) (C.sub_mem hc₁ hc₂) hne
      omega
    have hc : c₁ = c₂ := sub_eq_zero.mp hcz
    subst hc
    have he : e₁ = e₂ := add_left_cancel hEq
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext he)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi] at hcard
  have hCcard : Fintype.card C = 2 ^ k := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
    rw [hC, ZMod.card] at this
    exact this
  rw [hCcard] at hcard
  simpa [ZMod.card] using hcard

private def supportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i ≠ 0)
  invFun s := fun i => if i ∈ s then 1 else 0
  left_inv x := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ((zmod2_ne_zero_iff (x i)).mp h).symm
    · exact (not_not.mp h).symm
  right_inv s := by
    ext i
    simp

private lemma card_hammingBall_ge_one (n : ℕ) : 1 + n ≤ (hammingBall n 1).card := by
  let S : Finset (Finset (Fin n)) :=
    Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ
  have hdisj : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin n)))
      (Finset.powersetCard 1 Finset.univ) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    rw [Finset.mem_powersetCard] at hs0 hs1
    omega
  have hScard : S.card = 1 + n := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_fin, Nat.choose_zero_right, Nat.choose_one_right]
  have hsub : S.map (supportEquiv n).symm.toEmbedding ⊆ hammingBall n 1 := by
    intro x hx
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hx
    rcases hx with ⟨s, hs, rfl⟩
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hwt : hammingWeight ((supportEquiv n).symm s) = s.card := by
      unfold hammingWeight
      have hEq : Finset.univ.filter (fun i => (supportEquiv n).symm s i ≠ 0) =
          supportEquiv n ((supportEquiv n).symm s) := rfl
      rw [hEq, Equiv.apply_symm_apply]
    rw [hwt]
    simp only [S, Finset.mem_union, Finset.mem_powersetCard] at hs
    rcases hs with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  calc 1 + n = S.card := hScard.symm
    _ = (S.map (supportEquiv n).symm.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ (hammingBall n 1).card := Finset.card_le_card hsub

private lemma card_hammingBall_ge_two (n : ℕ) :
    1 + n + n.choose 2 ≤ (hammingBall n 2).card := by
  let S0 : Finset (Finset (Fin n)) := Finset.powersetCard 0 Finset.univ
  let S1 : Finset (Finset (Fin n)) := Finset.powersetCard 1 Finset.univ
  let S2 : Finset (Finset (Fin n)) := Finset.powersetCard 2 Finset.univ
  let S : Finset (Finset (Fin n)) := (S0 ∪ S1) ∪ S2
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    simp only [S0, S1, Finset.mem_powersetCard] at hs0 hs1
    omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro s hs01 hs2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_powersetCard] at hs01 hs2
    rcases hs01 with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  have hScard : S.card = 1 + n + n.choose 2 := by
    simp only [S, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      S0, S1, S2, Finset.card_powersetCard, Finset.card_fin, Nat.choose_zero_right,
      Nat.choose_one_right]
  have hsub : S.map (supportEquiv n).symm.toEmbedding ⊆ hammingBall n 2 := by
    intro x hx
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hx
    rcases hx with ⟨s, hs, rfl⟩
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hwt : hammingWeight ((supportEquiv n).symm s) = s.card := by
      unfold hammingWeight
      have hEq : Finset.univ.filter (fun i => (supportEquiv n).symm s i ≠ 0) =
          supportEquiv n ((supportEquiv n).symm s) := rfl
      rw [hEq, Equiv.apply_symm_apply]
    rw [hwt]
    simp only [S, S0, S1, S2, Finset.mem_union, Finset.mem_powersetCard] at hs
    rcases hs with (⟨_, h0⟩ | ⟨_, h1⟩) | ⟨_, h2⟩ <;> omega
  calc 1 + n + n.choose 2 = S.card := hScard.symm
    _ = (S.map (supportEquiv n).symm.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ (hammingBall n 2).card := Finset.card_le_card hsub

private lemma not_feasible_d3_of_gt {n k : ℕ} (hgt : 2 ^ n < 2 ^ k * (1 + n)) :
    ¬ feasible n k 3 := by
  intro hf
  have h1 := sphere_packing (t := 1) hf
  have h2 := card_hammingBall_ge_one n
  have h3 : 2 ^ k * (1 + n) ≤ 2 ^ k * (hammingBall n 1).card := Nat.mul_le_mul_left _ h2
  omega

private lemma not_feasible_d5_of_gt {n k : ℕ} (hgt : 2 ^ n < 2 ^ k * (1 + n + n.choose 2)) :
    ¬ feasible n k 5 := by
  intro hf
  have h1 := sphere_packing (t := 2) hf
  have h2 := card_hammingBall_ge_two n
  have h3 : 2 ^ k * (1 + n + n.choose 2) ≤ 2 ^ k * (hammingBall n 2).card :=
    Nat.mul_le_mul_left _ h2
  omega

private lemma feasible_dist3_of_le {m r : ℕ} (hr : r ≤ m) (hle : m ≤ 2 ^ r - 1) :
    feasible m (m - r) 3 := by
  let S : Finset (Fin r → ZMod 2) := Finset.univ.erase 0
  have hScard : S.card = 2 ^ r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hScard ▸ hle)
  let e : Fin m ≃ T := (T.equivFinOfCardEq hTcard).symm
  let col : Fin m → (Fin r → ZMod 2) := fun j => (e j).1
  have hcol_ne : ∀ j, col j ≠ 0 := by
    intro j
    have hmem : (e j).1 ∈ S := hTS (e j).2
    exact (Finset.mem_erase.mp hmem).1
  have hcol_inj : Function.Injective col := fun j₁ j₂ h => e.injective (Subtype.ext h)
  let H : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun x => ∑ j : Fin m, x j • col j
      map_add' := fun x y => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp [mul_smul, Finset.smul_sum] }
  have hker_ge : m - r ≤ Module.finrank (ZMod 2) (LinearMap.ker H) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H
    rw [Module.finrank_fin_fun] at hrn
    have hrange : Module.finrank (ZMod 2) (LinearMap.range H) ≤ r := by
      calc Module.finrank (ZMod 2) (LinearMap.range H)
          ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := Submodule.finrank_le _
        _ = r := Module.finrank_fin_fun (ZMod 2)
    omega
  obtain ⟨D, hDK, hD⟩ := exists_subcode_finrank (LinearMap.ker H) rfl hker_ge
  refine ⟨D, hD, ?_⟩
  intro x hxD hx0
  have hxH : ∑ j : Fin m, x j • col j = 0 := hDK hxD
  have hsum_filt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => x j ≠ 0), col j = 0 := by
    rw [← hxH]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun j => x j ≠ 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ x j ≠ 0), x j • col j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simp [hj]
    have hone : ∑ j ∈ Finset.univ.filter (fun j : Fin m => x j ≠ 0), x j • col j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => x j ≠ 0), col j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(zmod2_ne_zero_iff (x j)).mp hj, one_smul]
    rw [hzero, add_zero, hone]
  have hpos := hammingWeight_pos hx0
  by_contra hlt
  have hcases : hammingWeight x = 1 ∨ hammingWeight x = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [ha, Finset.sum_singleton] at hsum_filt
    exact hcol_ne a hsum_filt
  · obtain ⟨a, b, hab, habs⟩ := Finset.card_eq_two.mp h2
    rw [habs, Finset.sum_pair hab] at hsum_filt
    have hEq : col a = col b := by
      funext i
      have hi := congrFun hsum_filt i
      have h1' : col a i + col b i = 0 := hi
      have h2' := congrArg (fun z => z + col b i) h1'
      simp only [add_assoc, zmod2_add_self, add_zero, zero_add] at h2'
      exact h2'
    exact hab (hcol_inj hEq)

private lemma feasible_dist4_of_le {m r : ℕ} (hr : r ≤ m) (hle : m ≤ 2 ^ r - 1) :
    feasible (m + 1) (m - r) 4 :=
  feasible_parity_extend (by decide : Odd 3) (feasible_dist3_of_le hr hle)

end SpherePackingAndConstructions

section Part1dExamples

private lemma ex_15_11_3 :
    optD 15 11 = 3 ∧ optN 11 3 = 15 ∧ optK 15 3 = 11 := by
  have hf : feasible 15 11 3 := feasible_dist3_of_le (m := 15) (r := 4) (by omega) (by norm_num)
  have hnf : ¬ feasible 14 11 3 := not_feasible_d3_of_gt (by norm_num)
  have hN : optN 11 3 = 15 := (optN_eq_iff (by omega) (by omega)).mpr ⟨hf, hnf⟩
  have ⟨hD, hK⟩ := part1a 15 11 3 (by omega) (by omega) hN
  exact ⟨hD, hN, hK⟩

private lemma ex_15_9_4 :
    optD 15 9 = 4 ∧ optN 9 4 = 14 ∧ optK 15 4 = 10 := by
  have hf14 : feasible 14 9 4 := feasible_dist4_of_le (m := 13) (r := 4) (by omega) (by norm_num)
  have hf15_9 : feasible 15 9 4 := feasible_mono_n (by omega) hf14
  have hnf13 : ¬ feasible 13 9 4 := fun h =>
    not_feasible_d3_of_gt (n := 12) (k := 9) (by norm_num) (feasible_puncture (by omega) h)
  have hN : optN 9 4 = 14 := (optN_eq_iff (by omega) (by omega)).mpr ⟨hf14, hnf13⟩
  have hnf15_5 : ¬ feasible 15 9 5 := not_feasible_d5_of_gt (by norm_num [Nat.choose])
  have hD : optD 15 9 = 4 := (optD_eq_iff (by omega) (by omega)).mpr ⟨hf15_9, hnf15_5⟩
  have hf15_10 : feasible 15 10 4 :=
    feasible_dist4_of_le (m := 14) (r := 4) (by omega) (by norm_num)
  have hnf15_11 : ¬ feasible 15 11 4 := fun h =>
    not_feasible_d3_of_gt (n := 14) (k := 11) (by norm_num) (feasible_puncture (by omega) h)
  have hK : optK 15 4 = 10 := (optK_eq_iff (by omega) (by omega)).mpr ⟨hf15_10, hnf15_11⟩
  exact ⟨hD, hN, hK⟩

private lemma ex_9_4_4 :
    optD 9 4 = 4 ∧ optK 9 4 = 4 ∧ optN 4 4 = 8 := by
  have hf8 : feasible 8 4 4 := feasible_dist4_of_le (m := 7) (r := 3) (by omega) (by norm_num)
  have hf9 : feasible 9 4 4 := feasible_mono_n (by omega) hf8
  have hnf7 : ¬ feasible 7 4 4 := fun h =>
    not_feasible_d3_of_gt (n := 6) (k := 4) (by norm_num) (feasible_puncture (by omega) h)
  have hN : optN 4 4 = 8 := (optN_eq_iff (by omega) (by omega)).mpr ⟨hf8, hnf7⟩
  have hnf9_5 : ¬ feasible 9 4 5 := not_feasible_d5_of_gt (by norm_num [Nat.choose])
  have hD : optD 9 4 = 4 := (optD_eq_iff (by omega) (by omega)).mpr ⟨hf9, hnf9_5⟩
  have hnf9_k5 : ¬ feasible 9 5 4 := fun h =>
    not_feasible_d3_of_gt (n := 8) (k := 5) (by norm_num) (feasible_puncture (by omega) h)
  have hK : optK 9 4 = 4 := (optK_eq_iff (by omega) (by omega)).mpr ⟨hf9, hnf9_k5⟩
  exact ⟨hD, hK, hN⟩

private lemma ex_4_1_3 :
    optK 4 3 = 1 ∧ optD 4 1 = 4 ∧ optN 1 3 = 3 := by
  have hnf4_2 : ¬ feasible 4 2 3 := not_feasible_d3_of_gt (by norm_num)
  have hK : optK 4 3 = 1 :=
    (optK_eq_iff (by omega) (by omega)).mpr ⟨feasible_k_one (by omega) (by omega), hnf4_2⟩
  have hD : optD 4 1 = 4 := by
    rw [optD_eq_iff (by omega) (by omega)]
    exact ⟨feasible_k_one (by omega) (by omega), fun h => by
      have := feasible_d_le_n (by omega) h
      omega⟩
  have hN : optN 1 3 = 3 := by
    rw [optN_eq_iff (by omega) (by omega)]
    exact ⟨feasible_k_one (by omega) (by omega), fun h => by
      have := feasible_d_le_n (by omega) h
      omega⟩
  exact ⟨hK, hD, hN⟩

private lemma ex_5_1_4 :
    optK 5 4 = 1 ∧ optD 5 1 = 5 ∧ optN 1 4 = 4 := by
  have hnf5_2 : ¬ feasible 5 2 4 := fun h =>
    not_feasible_d3_of_gt (n := 4) (k := 2) (by norm_num) (feasible_puncture (by omega) h)
  have hK : optK 5 4 = 1 :=
    (optK_eq_iff (by omega) (by omega)).mpr ⟨feasible_k_one (by omega) (by omega), hnf5_2⟩
  have hD : optD 5 1 = 5 := by
    rw [optD_eq_iff (by omega) (by omega)]
    exact ⟨feasible_k_one (by omega) (by omega), fun h => by
      have := feasible_d_le_n (by omega) h
      omega⟩
  have hN : optN 1 4 = 4 := by
    rw [optN_eq_iff (by omega) (by omega)]
    exact ⟨feasible_k_one (by omega) (by omega), fun h => by
      have := feasible_d_le_n (by omega) h
      omega⟩
  exact ⟨hK, hD, hN⟩

end Part1dExamples

section Part2CompleteGraphCode

private def cgEnc (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) where
  toFun x := ∑ i : Fin n, x i • completeGraphGenMatrix n i
  map_add' x y := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [mul_smul, Finset.smul_sum]

private lemma cgEnc_apply_left {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    cgEnc n x ⟨i.val, by omega⟩ = x i := by
  simp only [cgEnc, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, completeGraphGenMatrix, i.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    have hval : b.val ≠ i.val := fun h => hbi (Fin.ext h)
    simp [hval]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma cgEnc_apply_right {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    cgEnc n x ⟨n + i.val, by omega⟩ = (∑ a : Fin n, x a) + x i := by
  simp only [cgEnc, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, completeGraphGenMatrix]
  have hnotlt : ¬ (n + i.val < n) := by omega
  have hsub : n + i.val - n = i.val := by omega
  simp only [hnotlt, ↓reduceIte, hsub]
  have hsplit :
      (∑ a : Fin n, x a * (if a.val = i.val then 0 else 1)) + x i = ∑ a : Fin n, x a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have h1 : ∑ a ∈ Finset.univ.erase i, x a * (if a.val = i.val then 0 else 1) =
        ∑ a ∈ Finset.univ.erase i, x a := by
      apply Finset.sum_congr rfl
      intro a ha
      have hne : a.val ≠ i.val := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), h1]
    simp
  have h2 := congrArg (fun z => z + x i) hsplit
  simp only [add_assoc, zmod2_add_self, add_zero] at h2
  exact h2

private lemma cgEnc_injective (n : ℕ) : Function.Injective (cgEnc n) := by
  intro x y hxy
  funext i
  have h := congrFun hxy ⟨i.val, by omega⟩
  rw [cgEnc_apply_left, cgEnc_apply_left] at h
  exact h

private lemma range_cgEnc_eq (n : ℕ) :
    LinearMap.range (cgEnc n) = completeGraphCode n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    show (∑ i : Fin n, x i • completeGraphGenMatrix n i) ∈ completeGraphCode n
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · unfold completeGraphCode
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    simp only [cgEnc, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Pi.single_eq_of_ne hbi]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

private lemma completeGraphCode_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (completeGraphCode n) = n := by
  rw [← range_cgEnc_eq, LinearMap.finrank_range_of_inj (cgEnc_injective n),
    Module.finrank_fin_fun]

private lemma hammingWeight_split_two {n : ℕ} (v : Fin (2 * n) → ZMod 2) :
    hammingWeight v =
      hammingWeight (fun i : Fin n => v ⟨i.val, by omega⟩) +
      hammingWeight (fun i : Fin n => v ⟨n + i.val, by omega⟩) := by
  unfold hammingWeight
  let eL : Fin n ↪ Fin (2 * n) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eR : Fin n ↪ Fin (2 * n) :=
    ⟨fun i => ⟨n + i.val, by omega⟩, fun i₁ i₂ h => by
      have hval : n + i₁.val = n + i₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin n => v ⟨i.val, by omega⟩ ≠ 0)).map eL)
      ((Finset.univ.filter (fun i : Fin n => v ⟨n + i.val, by omega⟩ ≠ 0)).map eR) := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, eL, eR] at hjL hjR
    rcases hjL with ⟨i₁, _, rfl⟩
    rcases hjR with ⟨i₂, _, hEq⟩
    have hval : n + i₂.val = i₁.val := congrArg Fin.val hEq
    omega
  have hunion :
      Finset.univ.filter (fun j : Fin (2 * n) => v j ≠ 0) =
      (Finset.univ.filter (fun i : Fin n => v ⟨i.val, by omega⟩ ≠ 0)).map eL ∪
      (Finset.univ.filter (fun i : Fin n => v ⟨n + i.val, by omega⟩ ≠ 0)).map eR := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      eL, eR]
    constructor
    · intro hj
      by_cases hlt : j.val < n
      · left
        refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
        exact hj
      · right
        refine ⟨⟨j.val - n, by omega⟩, ?_, Fin.ext (by change n + (j.val - n) = j.val; omega)⟩
        have hj' : (⟨n + (j.val - n), by omega⟩ : Fin (2 * n)) = j :=
          Fin.ext (by change n + (j.val - n) = j.val; omega)
        rwa [hj']
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact hi
      · exact hi
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma hammingWeight_cgEnc {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight (cgEnc n x) =
      if Even (hammingWeight x) then 2 * hammingWeight x else n := by
  rw [hammingWeight_split_two]
  have hL : (fun i : Fin n => cgEnc n x ⟨i.val, by omega⟩) = x := by
    funext i
    exact cgEnc_apply_left x i
  have hR : (fun i : Fin n => cgEnc n x ⟨n + i.val, by omega⟩) =
      fun i : Fin n => (hammingWeight x : ZMod 2) + x i := by
    funext i
    rw [cgEnc_apply_right, sum_eq_cast_hammingWeight]
  rw [hL, hR]
  by_cases hev : Even (hammingWeight x)
  · simp only [hev, ↓reduceIte]
    have hcast : (hammingWeight x : ZMod 2) = 0 := by
      rcases hev with ⟨m, hm⟩
      rw [hm]
      push_cast
      exact zmod2_add_self (m : ZMod 2)
    simp only [hcast, zero_add]
    change hammingWeight x + hammingWeight x = 2 * hammingWeight x
    omega
  · simp only [hev, ↓reduceIte]
    have hodd : Odd (hammingWeight x) := Nat.not_even_iff_odd.mp hev
    have hcast : (hammingWeight x : ZMod 2) = 1 :=
      (zmod2_ne_zero_iff _).mp (zmod2_cast_nat_ne_zero_of_odd hodd)
    simp only [hcast]
    have hcomp : hammingWeight (fun i : Fin n => (1 : ZMod 2) + x i) + hammingWeight x = n := by
      unfold hammingWeight
      let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (1 : ZMod 2) + x i ≠ 0)
      let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i ≠ 0)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
          zmod2_one_add_ne_zero_iff] at hiA hiB
        exact hiB hiA
      have hunion : A ∪ B = Finset.univ := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          zmod2_one_add_ne_zero_iff, iff_true]
        exact em (x i = 0)
      calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (Fin n)).card := by rw [hunion]
        _ = n := Finset.card_fin n
    omega

private lemma completeGraphCode_minDist {n : ℕ} (hn : 1 ≤ n) :
    minDist (completeGraphCode n) = min n 4 := by
  have hge : ∀ v ∈ completeGraphCode n, v ≠ 0 → min n 4 ≤ hammingWeight v := by
    intro v hv hv0
    rw [← range_cgEnc_eq] at hv
    rcases hv with ⟨x, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv0
      exact hv0 rfl
    have hpos := hammingWeight_pos hx0
    rw [hammingWeight_cgEnc]
    split_ifs with hev
    · rcases hev with ⟨m, hm⟩
      omega
    · omega
  have hex : ∃ v ∈ completeGraphCode n, v ≠ 0 ∧ hammingWeight v = min n 4 := by
    by_cases h4 : n ≤ 4
    · let x : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      have hwt_x : hammingWeight x = 1 := by
        unfold hammingWeight
        have hfilt : Finset.univ.filter (fun i : Fin n => x i ≠ 0) = {⟨0, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
          by_cases h : i = ⟨0, by omega⟩
          · subst h
            simp
          · simp [h]
        rw [hfilt, Finset.card_singleton]
      refine ⟨cgEnc n x, ?_, ?_, ?_⟩
      · rw [← range_cgEnc_eq]
        exact ⟨x, rfl⟩
      · intro h0
        have := cgEnc_injective n (h0.trans (map_zero (cgEnc n)).symm)
        have h1 := (hammingWeight_eq_zero_iff x).mpr this
        omega
      · rw [hammingWeight_cgEnc, hwt_x]
        have hne : ¬ Even 1 := by decide
        simp [hne, h4]
    · let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        simp [i0, i1] at this
      let x : Fin n → ZMod 2 := Pi.single i0 1 + Pi.single i1 1
      have hwt_x : hammingWeight x = 2 := by
        unfold hammingWeight
        have hfilt : Finset.univ.filter (fun i : Fin n => x i ≠ 0) = {i0, i1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, x, Pi.add_apply]
          by_cases h0 : i = i0
          · subst h0
            simp [Pi.single_eq_of_ne hi01]
          · by_cases h1 : i = i1
            · subst h1
              simp [Pi.single_eq_of_ne hi01.symm]
            · simp [h0, h1]
        rw [hfilt, Finset.card_pair hi01]
      refine ⟨cgEnc n x, ?_, ?_, ?_⟩
      · rw [← range_cgEnc_eq]
        exact ⟨x, rfl⟩
      · intro h0
        have := cgEnc_injective n (h0.trans (map_zero (cgEnc n)).symm)
        have h1 := (hammingWeight_eq_zero_iff x).mpr this
        omega
      · rw [hammingWeight_cgEnc, hwt_x]
        have hev : Even 2 := by decide
        simp only [hev, ↓reduceIte]
        omega
  unfold minDist
  rcases hex with ⟨v, hvC, hv0, hvw⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨v, hvC, hv0, hvw⟩
  · exact le_csInf ⟨min n 4, v, hvC, hv0, hvw⟩ (by
      rintro w ⟨u, huC, hu0, rfl⟩
      exact hge u huC hu0)

private lemma two_mul_le_two_pow_sub_two {n : ℕ} (hn : 6 ≤ n) :
    2 * n - 2 ≤ 2 ^ (n - 2) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (6 + (m + 1) - 2) = 2 * 2 ^ (6 + m - 2) := by
      have : 6 + (m + 1) - 2 = (6 + m - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (6 + m - 2) := Nat.one_le_two_pow
    omega

private lemma part2 :
    ∀ n : ℕ, 1 ≤ n →
      Module.finrank (ZMod 2) (completeGraphCode n) = n ∧
      minDist (completeGraphCode n) = min n 4 ∧
      ((optD (2 * n) n = minDist (completeGraphCode n) ∧
        optN n (minDist (completeGraphCode n)) = 2 * n ∧
        optK (2 * n) (minDist (completeGraphCode n)) = n) ↔
        n = 3 ∨ n = 4 ∨ n = 5) := by
  intro n hn
  have hrank : Module.finrank (ZMod 2) (completeGraphCode n) = n := completeGraphCode_finrank n
  have hmd : minDist (completeGraphCode n) = min n 4 := completeGraphCode_minDist hn
  refine ⟨hrank, hmd, ?_⟩
  rw [hmd]
  have hfeas : feasible (2 * n) n (min n 4) := by
    refine ⟨completeGraphCode n, hrank, ?_⟩
    intro v hv hv0
    rw [← hmd]
    exact Nat.sInf_le ⟨v, hv, hv0, rfl⟩
  constructor
  · rintro ⟨_, hoptN, _⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hn3, hn4, hn5⟩
    have hcases : n = 1 ∨ n = 2 ∨ 6 ≤ n := by omega
    rcases hcases with rfl | rfl | hn6
    · have hle : optN 1 1 ≤ 1 := optN_le (feasible_one_d (n := 1) (k := 1) (by omega))
      have hmin1 : min 1 4 = 1 := rfl
      rw [hmin1] at hoptN
      omega
    · have hf3 : feasible 3 2 2 :=
        feasible_parity_extend (by decide : Odd 1) (feasible_one_d (n := 2) (k := 2) (by omega))
      have hle : optN 2 2 ≤ 3 := optN_le hf3
      have hmin2 : min 2 4 = 2 := rfl
      rw [hmin2] at hoptN
      omega
    · have hmin : min n 4 = 4 := by omega
      rw [hmin] at hoptN
      have hfprev : feasible (2 * n - 1) n 4 := by
        have h1 := feasible_dist4_of_le (m := 2 * n - 2) (r := n - 2)
          (by omega) (two_mul_le_two_pow_sub_two hn6)
        have hlen : (2 * n - 2) + 1 = 2 * n - 1 := by omega
        have hdim : (2 * n - 2) - (n - 2) = n := by omega
        rwa [hlen, hdim] at h1
      have hle : optN n 4 ≤ 2 * n - 1 := optN_le hfprev
      omega
  · intro hmem
    have hoptN : optN n (min n 4) = 2 * n := by
      rcases hmem with rfl | rfl | rfl
      · rw [optN_eq_iff (by omega) (by omega)]
        exact ⟨hfeas, not_feasible_d3_of_gt (by norm_num)⟩
      · rw [optN_eq_iff (by omega) (by omega)]
        exact ⟨hfeas, fun h =>
          not_feasible_d3_of_gt (n := 6) (k := 4) (by norm_num) (feasible_puncture (by omega) h)⟩
      · rw [optN_eq_iff (by omega) (by omega)]
        exact ⟨hfeas, fun h =>
          not_feasible_d3_of_gt (n := 8) (k := 5) (by norm_num) (feasible_puncture (by omega) h)⟩
    have hd1 : 1 ≤ min n 4 := by omega
    have ⟨hoptD, hoptK⟩ := part1a (2 * n) n (min n 4) hn hd1 hoptN
    exact ⟨hoptD, hoptN, hoptK⟩

end Part2CompleteGraphCode

end OMA.P_mo_233553_c3

theorem OMA.solution : type_of% @OMA.S_mo_233553_c3.main :=
  ⟨OMA.P_mo_233553_c3.part1a,
   OMA.P_mo_233553_c3.part1b,
   OMA.P_mo_233553_c3.part1c,
   OMA.P_mo_233553_c3.ex_15_11_3,
   OMA.P_mo_233553_c3.ex_15_9_4,
   OMA.P_mo_233553_c3.ex_9_4_4,
   OMA.P_mo_233553_c3.ex_4_1_3,
   OMA.P_mo_233553_c3.ex_5_1_4,
   OMA.P_mo_233553_c3.part2⟩
