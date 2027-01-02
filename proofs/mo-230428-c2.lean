import OMAStatements.S_mo_230428_c2

open OMA.S_mo_230428_c2

private theorem freq_here {I : Type} [Fintype I] (s : I → ℝ) (i : I) :
    0 < freq s (s i) := by
  classical
  unfold freq
  have h := Finset.single_le_sum
    (f := fun j : I => if s j = s i then (1 : ℕ) else 0)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa using h

private theorem freq_witness {I : Type} [Fintype I] (s : I → ℝ) (x : ℝ)
    (h : 0 < freq s x) : ∃ i, s i = x := by
  classical
  by_contra! h'
  simp [freq, h'] at h

private abbrev Params (m n : ℕ) :=
  (Fin m → Grid m n) × (Fin n → Grid m n) × Grid m n

private noncomputable def candidate {m n : ℕ} (q : Params m n) (s : Grid m n → ℝ)
    (i : Grid m n) : ℝ :=
  s (q.1 i.1) * s (q.2.1 i.2) / s q.2.2

private def test {m n : ℕ} (q : Params m n) (s : Grid m n → ℝ) : Prop :=
  ∀ i, freq s (s i) = freq (candidate q s) (s i) ∧
       freq s (candidate q s i) = freq (candidate q s) (candidate q s i)

private theorem test_correct (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (s : Grid m n → ℝ) : (∃ q, test q s) ↔ Factors m n s := by
  classical
  constructor
  · rintro ⟨q, h⟩
    refine ⟨fun i => s (q.1 i), fun j => s (q.2.1 j) / s q.2.2, ?_⟩
    intro x
    change freq s x = freq (fun p : Grid m n => s (q.1 p.1) *
      (s (q.2.1 p.2) / s q.2.2)) x
    simp_rw [← mul_div_assoc]
    change freq s x = freq (candidate q s) x
    by_cases hs : ∃ i, s i = x
    · obtain ⟨i, rfl⟩ := hs
      exact (h i).1
    by_cases ht : ∃ i, candidate q s i = x
    · obtain ⟨i, rfl⟩ := ht
      exact (h i).2
    push_neg at hs ht
    simp [freq, hs, ht]
  · rintro ⟨a, b, hab⟩
    let t : Grid m n → ℝ := fun p => a p.1 * b p.2
    have hst : ∀ x, freq s x = freq t x := hab
    have pick : ∀ i, ∃ j, s j = t i := fun i =>
      freq_witness s (t i) (by rw [hst]; exact freq_here t i)
    choose f hf using pick
    have finish : ∀ q, (∀ i, candidate q s i = t i) → test q s := by
      intro q h
      have he : candidate q s = t := funext h
      intro i
      rw [he]
      exact ⟨hst _, hst _⟩
    by_cases hp : ∃ p, t p ≠ 0
    · obtain ⟨p, hp⟩ := hp
      refine ⟨(fun i => f (i, p.2), fun j => f (p.1, j), f p), finish _ ?_⟩
      intro i
      simp only [candidate, hf, t]
      apply (div_eq_iff hp).2
      ring
    · push_neg at hp
      let p : Grid m n := (⟨0, hm⟩, ⟨0, hn⟩)
      refine ⟨(fun _ => f p, fun _ => f p, f p), finish _ ?_⟩
      intro i
      simp [candidate, hf, hp]

private theorem candidate_cost {m n : ℕ} (q : Params m n) (i : Grid m n) :
    ExprCost (fun s => candidate q s i) 6 := by
  exact ExprCost.div (ExprCost.mul (ExprCost.read _) (ExprCost.read _)) (ExprCost.read _)

private theorem test_cost {m n : ℕ} (q : Params m n) :
    Cost (test q) (m*n * (m*n * 36 + 4)) := by
  let N := Fintype.card (Grid m n)
  have h (i : Grid m n) :
      Cost (fun s => freq s (s i) = freq (candidate q s) (s i) ∧
        freq s (candidate q s i) = freq (candidate q s) (candidate q s i))
        ((N * 13 + 1) + (N * 23 + 1) + 1) :=
    Cost.both (Cost.scan (candidate_cost q) (ExprCost.read i))
      (Cost.scan (candidate_cost q) (candidate_cost q i))
  have hc : Cost (test q) (N * ((N * 13 + 1) + (N * 23 + 1) + 1 + 1)) :=
    Cost.all h
  have hN : N = m*n := by simp [N, Grid]
  rw [hN] at hc
  convert hc using 1 <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_230428_c2.main := by
  intro m n hm hn
  dsimp only
  have hc := Cost.any (fun q : Params m n => test_cost q)
  have he : (fun s => ∃ q : Params m n, test q s) = Factors m n :=
    funext fun s => propext (test_correct m n hm hn s)
  rw [he] at hc
  convert hc using 1
  simp [Params, Grid, Fintype.card_fun, pow_add, mul_assoc]
