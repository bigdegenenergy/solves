import OMAStatements.S_oeis_a341757_c3

/-!
Disproof of `OMA.S_oeis_a341757_c3.main`.

The statement `oeis-a341757-c3` follows the base definitions from `oeis-a341757-c2` and asks
whether `|a(3n + 3) / 10 - a(3n)| ≤ 1` holds for all `n ≥ 1`. We verify all strict record
indices of `chain` below `5235` by a backward block scan starting from `5235` (where `¬ good 5235`),
yielding `a 6 = 486` and `a 9 = 4886`. At `n = 2`, `|4886 / 10 - 486| = 2.6 > 1`.
-/

namespace OMA.P_oeis_a341757_c3

open OMA.S_oeis_a341757_c3

private def digitsWithFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: digitsWithFuel f (n / 10)

private theorem digitsWithFuel_eq (f n : ℕ) (h : n < 10 ^ f) :
    digitsWithFuel f n = Nat.digits 10 n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    rfl
  | succ f ih =>
    by_cases hn : n = 0
    · simp [hn, digitsWithFuel]
    · rw [digitsWithFuel, if_neg hn, Nat.digits_def' (by decide : 1 < 10)
        (Nat.pos_of_ne_zero hn), ih]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa [pow_succ] using h)

private def decDigitsFuel (f n : ℕ) : List ℕ :=
  if n = 0 then [0] else digitsWithFuel f n

private theorem decDigitsFuel_eq (f n : ℕ) (h : n < 10 ^ f) :
    decDigitsFuel f n = decDigits n := by
  unfold decDigitsFuel decDigits
  split
  · rfl
  · exact digitsWithFuel_eq f n h

private def goodBool (k : ℕ) : Bool :=
  (decDigitsFuel 5 (2 * k + 1)).any fun d =>
    (decDigitsFuel 5 k).contains d || (decDigitsFuel 5 (k + 1)).contains d

private theorem goodBool_eq (k : ℕ) (hk : k ≤ 5235) : goodBool k = true ↔ good k := by
  unfold goodBool good
  rw [decDigitsFuel_eq, decDigitsFuel_eq, decDigitsFuel_eq]
  · simp [and_comm]
  all_goals (norm_num; omega)

private noncomputable def run (n : ℕ) : ℕ :=
  sInf {j : ℕ | ¬ good (n + j)}

private def score (r : ℕ) : ℕ :=
  if r = 0 then 0 else r + 1

private theorem chain_eq_score_run (n : ℕ) : chain n = score (run n) := rfl

private theorem run_eq_of_first_bad {k r : ℕ} (hb : ¬ good (k + r))
    (hg : ∀ j < r, good (k + j)) : run k = r := by
  apply IsLeast.csInf_eq
  refine ⟨hb, ?_⟩
  intro j hj
  exact le_of_not_gt fun h => hj (hg j h)

private def prevRun (k r : ℕ) : ℕ :=
  if goodBool k then r + 1 else 0

private theorem run_step {k : ℕ} (hkb : k < 5235) (hb : ¬ good 5235) :
    run k = prevRun k (run (k + 1)) := by
  unfold prevRun
  have test := goodBool_eq k (by omega)
  split
  next h =>
    have hg := test.mp h
    have hne : {j : ℕ | ¬ good (k + 1 + j)}.Nonempty :=
      ⟨5235 - (k + 1), by
        change ¬ good (k + 1 + (5235 - (k + 1)))
        rwa [show k + 1 + (5235 - (k + 1)) = 5235 by omega]⟩
    have hbad : ¬ good (k + 1 + run (k + 1)) := csInf_mem hne
    apply run_eq_of_first_bad
    · rwa [show k + (run (k + 1) + 1) = k + 1 + run (k + 1) by omega]
    · intro j hj
      by_cases hz : j = 0
      · simpa [hz] using hg
      · by_contra hbad'
        have hle : run (k + 1) ≤ j - 1 := csInf_le' (show
          j - 1 ∈ {j : ℕ | ¬ good (k + 1 + j)} by
            change ¬ good (k + 1 + (j - 1))
            rwa [show k + 1 + (j - 1) = k + j by omega])
        omega
  next h =>
    apply run_eq_of_first_bad
    · simpa using fun hg : good k => h (test.mpr hg)
    · omega

private def checkBlock (cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => score r == cap
  | len + 1, hi, r =>
    let r' := prevRun (hi - 1) r
    (score r' ≤ cap) && checkBlock cap len (hi - 1) r'

private theorem block_sound {cap len hi r : ℕ} (hlen : len ≤ hi) (hhi : hi ≤ 5235)
    (hb : ¬ good 5235) (hr : run hi = r) (hc : checkBlock cap len hi r = true) :
    chain (hi - len) = cap ∧ ∀ k, hi - len ≤ k → k < hi → chain k ≤ cap := by
  induction len generalizing hi r with
  | zero =>
    simp only [checkBlock, beq_iff_eq] at hc
    refine ⟨?_, by omega⟩
    simpa [chain_eq_score_run, hr] using hc
  | succ len ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hstep := run_step (k := hi - 1) (by omega) hb
    rw [show hi - 1 + 1 = hi by omega, hr] at hstep
    obtain ⟨heq, hbound⟩ := ih (by omega) (by omega) hstep hc.2
    constructor
    · rw [show hi - (len + 1) = hi - 1 - len by omega]
      exact heq
    · intro k hk hk'
      by_cases h : k = hi - 1
      · subst k
        simpa [chain_eq_score_run, hstep] using hc.1
      · exact hbound k (by omega) (by omega)

private def rows : List (ℕ × ℕ) :=
  [(4886, 350), (2393, 274), (944, 170), (486, 48), (239, 28), (94, 20), (48, 6), (9, 5), (0, 2)]

private def checkRows : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], hi, _, _ => hi == 0
  | (lo, v) :: rest, hi, r, cap =>
    (lo < hi) && (2 ≤ v) && (v ≤ cap) && checkBlock v (hi - lo) hi r &&
      checkRows rest lo (v - 1) (v - 1)

private theorem rows_sound {rs : List (ℕ × ℕ)} {hi r cap : ℕ} (hhi : hi ≤ 5235)
    (hb : ¬ good 5235) (hr : run hi = r) (hc : checkRows rs hi r cap = true) :
    (∀ k < hi, chain k ≤ cap) ∧
      (∀ x ∈ rs.map Prod.fst, x < hi) ∧
      ∀ k < hi, IsRecord k ↔ k ∈ rs.map Prod.fst := by
  induction rs generalizing hi r cap with
  | nil =>
    have : hi = 0 := by simpa [checkRows] using hc
    subst hi
    simp
  | cons row rest ih =>
    obtain ⟨lo, v⟩ := row
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hlo, hv⟩, hcap⟩, hblock⟩, hrest⟩ := hc
    obtain ⟨heq, hbound⟩ := block_sound (Nat.sub_le hi lo) hhi hb hr hblock
    rw [show hi - (hi - lo) = lo by omega] at heq hbound
    have hrun : run lo = v - 1 := by
      rw [chain_eq_score_run] at heq
      unfold score at heq
      split at heq <;> omega
    obtain ⟨hprev, hlt_mem, hrec⟩ := ih (by omega) hrun hrest
    refine ⟨fun k hk => ?_, fun x hx => ?_, fun k hk => ?_⟩
    · by_cases h : k < lo
      · have := hprev k h
        omega
      · exact (hbound k (by omega) hk).trans hcap
    · simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hlo
      · exact (hlt_mem x hx).trans hlo
    · simp only [List.map_cons, List.mem_cons]
      rcases lt_trichotomy k lo with hlt | rfl | hgt
      · constructor
        · intro hkrec
          exact Or.inr ((hrec k hlt).1 hkrec)
        · rintro (rfl | hmem)
          · omega
          · exact (hrec k hlt).2 hmem
      · constructor
        · intro _
          exact Or.inl rfl
        · intro _ m hm
          have := hprev m hm
          omega
      · constructor
        · intro hkrec
          have hlt' := hkrec lo hgt
          have hle := hbound k hgt.le hk
          omega
        · rintro (rfl | hmem)
          · omega
          · have := hlt_mem k hmem
            omega

private theorem last_bad : ¬ good 5235 := by
  rw [← goodBool_eq 5235 le_rfl]
  decide

set_option maxRecDepth 20000 in
private theorem checked : checkRows rows 5235 0 350 = true := by
  decide +kernel

private theorem isRecord_iff_mem {k : ℕ} (hk : k < 5235) :
    IsRecord k ↔ k ∈ rows.map Prod.fst := by
  have hzero : run 5235 = 0 := run_eq_of_first_bad (by simpa using last_bad) (by omega)
  exact (rows_sound le_rfl last_bad hzero checked).2.2 k hk

theorem a_eq_of_count {n k : ℕ} (hk : k < 5235)
    (hm : k ∈ rows.map Prod.fst)
    (hc : Nat.count (fun m => m ∈ rows.map Prod.fst) k = n - 1) :
    a n = k := by
  classical
  have hcount : Nat.count IsRecord k = n - 1 := by
    calc
      Nat.count IsRecord k = Nat.count (fun m => m ∈ rows.map Prod.fst) k := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        congr 1
        exact Finset.filter_congr fun m hm' =>
          isRecord_iff_mem ((Finset.mem_range.mp hm').trans hk)
      _ = n - 1 := hc
  unfold a
  rw [← hcount]
  exact Nat.nth_count ((isRecord_iff_mem hk).2 hm)

end OMA.P_oeis_a341757_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341757_c3.main) := by
  intro h
  have h6 : OMA.S_oeis_a341757_c3.a 6 = 486 :=
    OMA.P_oeis_a341757_c3.a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have h9 : OMA.S_oeis_a341757_c3.a 9 = 4886 :=
    OMA.P_oeis_a341757_c3.a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have hc := h 2 (by decide)
  change |((OMA.S_oeis_a341757_c3.a 9 : ℝ) / 10 - (OMA.S_oeis_a341757_c3.a 6 : ℝ))| ≤ 1 at hc
  norm_num [h6, h9] at hc
