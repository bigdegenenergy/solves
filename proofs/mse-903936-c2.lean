import OMAStatements.S_mse_903936_c2

open OMA.S_mse_903936_c2
open Task

private def early : Task → ℝ
  | A | B => 0
  | C => 3
  | D | E => 10
  | F => 18
  | G | I => 25
  | H => 58
  | J => 45
  | K => 118

private def late : Task → ℝ
  | A => 0
  | B => 8
  | C => 3
  | D => 38
  | E => 18
  | F => 18
  | G | I => 33
  | H => 58
  | J => 53
  | K => 118

private theorem early_feasible : feasible 133 early := by
  norm_num [feasible, early]

private theorem early_le {t : ℝ} {s : Task → ℝ} (h : feasible t s) (v : Task) :
    early v ≤ s v := by
  obtain ⟨a, b, ac, cf, bd, be, eg, ei, fh, dh, gh, ij, hk, jk, kt⟩ := h
  cases v <;> norm_num [early] <;> linarith

private theorem le_late {s : Task → ℝ} (h : feasible 133 s) (v : Task) :
    s v ≤ late v := by
  obtain ⟨a, b, ac, cf, bd, be, eg, ei, fh, dh, gh, ij, hk, jk, kt⟩ := h
  cases v <;> norm_num [late] <;> linarith

private theorem late_eq (v : Task) : late v = early v + slack v := by
  cases v <;> norm_num [late, early, slack]

private theorem min_step {a b x y c : ℝ} (h₁ : a + c ≤ x) (h₂ : b + c ≤ y) :
    min a b + c ≤ min x y := by
  apply le_min
  · linarith only [min_le_left a b, h₁]
  · linarith only [min_le_right a b, h₂]

private theorem clipped_feasible {d : ℝ} (hd : 0 ≤ d) :
    feasible 133 (fun v => min (early v + d) (late v)) := by
  unfold feasible
  refine ⟨le_min ?_ ?_, le_min ?_ ?_, min_step ?_ ?_, min_step ?_ ?_,
    min_step ?_ ?_, min_step ?_ ?_, min_step ?_ ?_, min_step ?_ ?_,
    min_step ?_ ?_, min_step ?_ ?_, min_step ?_ ?_, min_step ?_ ?_,
    min_step ?_ ?_, min_step ?_ ?_, ?_⟩
  all_goals norm_num [early, late] at *
  all_goals first | linarith | linarith only [min_le_right (118 + d) (118 : ℝ)]

theorem OMA.solution : type_of% @OMA.S_mse_903936_c2.main := by
  refine ⟨⟨⟨early, early_feasible⟩, ?_⟩, ⟨early, early_feasible, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs⟩ := ht
    have h := early_le hs K
    change 118 ≤ s K at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, kt⟩ := hs
    linarith
  · intro t s hs v
    exact early_le hs v
  · intro v d
    constructor
    · rintro ⟨s, hs, heq⟩
      have hl := early_le hs v
      have hu := le_late hs v
      rw [late_eq v] at hu
      constructor <;> linarith
    · rintro ⟨hd, hu⟩
      refine ⟨_, clipped_feasible hd, min_eq_left ?_⟩
      rw [late_eq v]
      linarith only [hu]
  · intro v hv
    cases v <;> norm_num [slack] at *
