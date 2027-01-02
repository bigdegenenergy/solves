import OMAStatements.S_mo_228056_c2

open OMA.S_mo_228056_c2
open scoped BigOperators

private theorem colCard (n : ℕ) : Fintype.card (Col n) = n * (n + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.add_sub_cancel, Nat.mul_comm]

private theorem nodes_checks {n : ℕ} (l : List (Fin n × Fin n)) :
    (checks l).nodes = 7 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    simp [checks, Test.nodes, ih]
    omega

private theorem eval_checks {n : ℕ} (a : Query n → Bool) (l : List (Fin n × Fin n)) :
    (checks l).eval a = true ↔ a none = true ∧ ∀ p ∈ l,
      a (some (s(p.1,p.2), a (some (s(p.1,p.1), true)) &&
        a (some (s(p.2,p.2), true)))) = true := by
  induction l with
  | nil => simp [checks, Test.eval]
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    cases hi : a (some (s(i,i), true)) <;>
      cases hj : a (some (s(j,j), true)) <;>
      simp [checks, Test.eval, hi, hj, ih, or_imp, forall_and] <;> tauto

private theorem full_iff {R C : Type} [Fintype C] (M : Matrix R C ℚ) :
    M.rank = Fintype.card C ↔ ∀ u, M.mulVec u = 0 → u = 0 := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, ← Matrix.rank] at h
  rw [← Matrix.ker_mulVecLin_eq_bot_iff, ← Submodule.finrank_eq_zero]
  omega

private theorem pin_iff {n m : ℕ} (A : Data n m) (b : Fin m → ℤ)
    (h : (rational A).rank = Fintype.card (Col n)) (q : Query n) :
    answer A b q = true ↔ ∃ z : Col n → ℚ,
      ((rational A).mulVec z = fun r => (b r : ℚ)) ∧
      ∀ k v, q = some (k,v) → z k = (bit v : ℚ) := by
  let P := rational (probe A b q)
  have row (u : Option (Col n) → ℚ) (r : Fin m) :
      P.mulVec u (some r) =
        (b r : ℚ) * u none + (rational A).mulVec (fun k => u (some k)) r := by
    simp [P, Matrix.mulVec, dotProduct, Fintype.sum_option, rational, probe]
  have last (u : Option (Col n) → ℚ) :
      P.mulVec u none = match q with
        | none => 0
        | some (k,v) => (bit v : ℚ) * u none + u (some k) := by
    cases q with
    | none => simp [P, Matrix.mulVec, dotProduct, Fintype.sum_option, rational, probe, pinRow, pinValue]
    | some p =>
      rcases p with ⟨k,v⟩
      classical
      simp [P, Matrix.mulVec, dotProduct, Fintype.sum_option, rational, probe, pinRow, pinValue,
        apply_ite, ite_mul]
  rw [answer, decide_eq_true_eq]
  change P.rank < Fintype.card _ ↔ _
  rw [lt_iff_le_and_ne, and_iff_right P.rank_le_card_width]
  change (¬ P.rank = Fintype.card _) ↔ _
  rw [full_iff]
  push_neg
  constructor
  · rintro ⟨u, hu, hne⟩
    have hn : u none ≠ 0 := by
      intro he
      have hs : (rational A).mulVec (fun k => u (some k)) = 0 := by
        funext r
        simpa [he, row] using congrFun hu (some r)
      have hz := (full_iff _).mp h _ hs
      apply hne
      funext c
      cases c with
      | none => exact he
      | some k => exact congrFun hz k
    refine ⟨fun k => u (some k) / (-u none), ?_, ?_⟩
    · funext r
      have hh := congrFun hu (some r)
      rw [row] at hh
      simp only [Matrix.mulVec, dotProduct, ← mul_div_assoc, ← Finset.sum_div]
      apply (div_eq_iff (neg_ne_zero.mpr hn)).mpr
      change (b r : ℚ) * u none + _ = 0 at hh
      simp only [Matrix.mulVec, dotProduct] at hh
      linear_combination hh
    · rintro k v rfl
      have hh := congrFun hu none
      rw [last] at hh
      apply (div_eq_iff (neg_ne_zero.mpr hn)).mpr
      change (bit v : ℚ) * u none + u (some k) = 0 at hh
      linear_combination hh
  · rintro ⟨z, hz, hp⟩
    let u : Option (Col n) → ℚ := fun c => c.elim (-1) z
    refine ⟨u, ?_, ?_⟩
    · funext c
      cases c with
      | some r =>
        rw [row]
        change (b r : ℚ) * (-1) + (rational A).mulVec z r = 0
        rw [congrFun hz r]
        ring
      | none =>
        rw [last]
        cases q with
        | none => rfl
        | some p =>
          rcases p with ⟨k,v⟩
          change (bit v : ℚ) * (-1) + z k = 0
          rw [hp _ _ rfl]
          ring
    · intro he
      have hh := congrFun he none
      norm_num [u] at hh

private theorem alg_iff {n m : ℕ} (A : Data n m) (b : Fin m → ℤ)
    (h : (rational A).rank = Fintype.card (Col n)) :
    Feasible A b ↔ (algorithm n).eval (answer A b) = true := by
  have pin := pin_iff A b h
  have unique : ∀ {z w : Col n → ℚ},
      (rational A).mulVec z = (rational A).mulVec w → z = w := by
    intro z w he
    have hz : (rational A).mulVec (z - w) = 0 := by
      change (rational A).mulVecLin (z - w) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    exact sub_eq_zero.mp ((full_iff _).mp h _ hz)
  rw [algorithm, eval_checks]
  constructor
  · rintro ⟨x, hx⟩
    have hz : (rational A).mulVec (fun k => (mon x k : ℚ)) = fun r => (b r : ℚ) := by
      ext r
      simpa [Matrix.mulVec, dotProduct, rational] using congrArg (fun a : ℤ => (a : ℚ)) (hx r)
    have diag (i : Fin n) : answer A b (some (s(i,i), true)) = x i := by
      have hm : mon x s(i,i) = bit (x i) := by cases he : x i <;> simp [mon, bit, he]
      cases hi : x i
      · cases ha : answer A b (some (s(i,i), true))
        · rfl
        · obtain ⟨w, hw, hp⟩ := (pin _).mp ha
          have he := congrFun (unique (hw.trans hz.symm)) s(i,i)
          rw [hp _ _ rfl, hm, hi] at he
          norm_num [bit] at he
      · apply (pin _).mpr
        exact ⟨_, hz, by rintro k v he; cases he; simp [hm, hi]⟩
    refine ⟨(pin _).mpr ⟨_, hz, by simp⟩, ?_⟩
    rintro ⟨i,j⟩ _
    dsimp
    rw [diag, diag]
    apply (pin _).mpr
    refine ⟨_, hz, ?_⟩
    rintro k v he
    cases he
    cases hi : x i <;> cases hj : x j <;> simp [mon, bit, hi, hj]
  · rintro ⟨hn, hp⟩
    obtain ⟨z, hz, _⟩ := (pin _).mp hn
    let x (i : Fin n) := answer A b (some (s(i,i), true))
    have hm (k : Col n) : (mon x k : ℚ) = z k := by
      refine Sym2.inductionOn k ?_
      intro i j
      obtain ⟨w, hw, hw'⟩ := (pin _).mp (hp (i,j) (by simp))
      rw [← unique (hw.trans hz.symm), hw' _ _ rfl]
      change (mon x s(i,j) : ℚ) = (bit (x i && x j) : ℚ)
      cases hi : x i <;> cases hj : x j <;> simp [mon, bit, hi, hj]
    refine ⟨x, fun r => ?_⟩
    have hr := congrFun hz r
    rw [← funext hm] at hr
    simp [Matrix.mulVec, dotProduct, rational] at hr
    exact_mod_cast hr

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_228056_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨colCard n, ?_, ?_⟩
    · rw [Fintype.card_option, Fintype.card_prod, colCard]
      have he : n * (n+1) % 2 = 0 := by
        rw [Nat.mul_mod, Nat.add_mod n 1 2]
        have := Nat.mod_lt n (by decide : 0 < 2)
        interval_cases n % 2 <;> decide
      simp
      omega
    · have hl : ((List.finRange n).product (List.finRange n)).length = n * n := by
        simpa only [SProd.sprod, List.instSProd, List.length_finRange] using List.length_product (List.finRange n) (List.finRange n)
      simp [algorithm, nodes_checks, pow_two, hl]
  · intro n m A b
    refine ⟨?_, ?_, ?_⟩
    · intro q r c
      cases r with
      | none =>
        cases c with
        | none =>
          cases q with
          | none => exact Or.inl rfl
          | some p => rcases p with ⟨j,v⟩; cases v <;> simp [probe, pinValue, bit]
        | some k =>
          cases q with
          | none => exact Or.inl rfl
          | some p =>
            rcases p with ⟨j,v⟩
            by_cases he : k = j <;> simp [probe, pinRow, he]
      | some i =>
        cases c with
        | none => exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
        | some k => exact Or.inr (Or.inr (Or.inr ⟨i, k, rfl⟩))
    · intro h
      refine ⟨?_, alg_iff A b h⟩
      calc
        _ = Fintype.card (Col n) := (colCard n).symm
        _ = (rational A).rank := h.symm
        _ ≤ m := (Matrix.rank_le_card_height (rational A)).trans_eq (Fintype.card_fin m)
    · intro B hB hA x r S
      rw [← colCard]
      calc
        _ ≤ ∑ k ∈ S, |A r k * mon x k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ S, B := by
          apply Finset.sum_le_sum
          intro k _
          induction k using Sym2.inductionOn with
          | hf i j =>
            cases hi : x i <;> cases hj : x j <;>
              simp [mon, bit, hi, hj, hB, hA]
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) hB
  · intro n m w t hm
    classical
    let edge (i : Fin n) : Col (n+1) := s((0 : Fin (n+1)), i.succ)
    have inj : Function.Injective edge := by
      intro i j h
      rcases Sym2.eq_iff.mp h with h | h
      · exact Fin.succ_injective _ h.2
      · exact (Fin.succ_ne_zero _ h.2).elim
    have entry (r : Fin m) (k : Col (n+1)) :
        starMatrix m w r k = ∑ i, if edge i = k then (w i : ℤ) else 0 := rfl
    have total (x : Fin (n+1) → Bool) (r : Fin m) :
        ∑ k, starMatrix m w r k * mon x k =
          bit (x 0) * ∑ i, (w i : ℤ) * bit (x i.succ) := by
      simp only [entry, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [edge, mon]
      ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x,hx⟩
      refine ⟨Fin.cases true x, fun r => ?_⟩
      simpa only [total, Fin.cases_zero, Fin.cases_succ, show bit true = 1 from rfl, one_mul] using hx
    · rintro ⟨x,hx⟩
      let r : Fin m := ⟨0,hm⟩
      have hh := hx r
      rw [total] at hh
      cases he : x 0
      · refine ⟨fun _ => false, ?_⟩
        simpa [bit] using (by simpa [he, bit] using hh : (0 : ℤ) = (t : ℤ))
      · exact ⟨fun i => x i.succ, by simpa [he, bit] using hh⟩
    · let v (k : Col (n+1)) : ℚ := ((∑ i, if edge i = k then (w i : ℤ) else 0 : ℤ) : ℚ)
      have he : rational (starMatrix m w) = Matrix.vecMulVec (fun _ : Fin m => (1 : ℚ)) v := by
        ext r k
        simp [rational, Matrix.vecMulVec, v, entry]
      rw [he]
      exact Matrix.rank_vecMulVec_le _ _
    · intro r k
      rw [entry]
      by_cases he : ∃ i, edge i = k
      · obtain ⟨i, rfl⟩ := he
        right
        refine ⟨i, ?_⟩
        simp only [inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · left
        push_neg at he
        simp [he]
