import OMAStatements.S_oeis_a135255_c2
import Mathlib

open OMA.S_oeis_a135255_c2

private theorem snocDecimal (w : List Nat) (d : Nat) :
    decimal (w ++ [d]) = 10 * decimal w + d := by
  simp [decimal, List.foldl_append]

private theorem splitTwo (w : List Nat) (h : 2 ≤ w.length) :
    ∃ p a b, w = (p ++ [a]) ++ [b] := by
  cases hr : w.reverse with
  | nil =>
    have hh := congrArg List.length hr
    simp only [List.length_reverse, List.length_nil, List.length_cons] at hh
    omega
  | cons b t =>
    cases t with
    | nil =>
      have hh := congrArg List.length hr
      simp only [List.length_reverse, List.length_nil, List.length_cons] at hh
      omega
    | cons a q =>
      refine ⟨q.reverse, a, b, ?_⟩
      simpa using congrArg List.reverse hr

private theorem noLexOne (w : List Nat) (hd : digits w)
    (h : List.Lex (· < ·) w [1]) : False := by
  cases w with
  | nil => exact hd.1 rfl
  | cons a p =>
    have ha := hd.2 a (by simp)
    cases h with
    | rel hlt => omega
    | cons htail => cases htail

private theorem lyndonEnd (w : List Nat) (h : lyndon w) (hl : 2 ≤ w.length) :
    w.length ≥ 2 ∧ (decimal w % 100 = 12 ∨ decimal w % 100 = 22) := by
  refine ⟨hl, ?_⟩
  obtain ⟨p, a, b, rfl⟩ := splitTwo w hl
  have ha := h.1.2 a (by simp)
  have hb := h.1.2 b (by simp)
  have hb2 : b = 2 := by
    rcases hb with rfl | hb
    · exfalso
      exact noLexOne _ h.1 (h.2 (p ++ [a]) [1] (by simp) (by simp) rfl)
    · exact hb
  rw [snocDecimal, snocDecimal]
  omega

private theorem totalPositive (ws : List (List Nat)) : 1 ≤ total ws := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    rw [total]
    omega

private theorem totalResidue (ws : List (List Nat))
    (h : ∀ w ∈ ws, lyndon w ∧ 2 ≤ w.length) :
    (2 + total ws) % 100 = (3 + 12 * ws.length + 10 * count22 ws) % 100 := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    let k := 3 + 12 * ws.length + 10 * count22 ws
    have hr := (lyndonEnd w hw.1 hw.2).2
    have hstep : (2 + total (w :: ws)) % 100 = (decimal w % 100 + k) % 100 := by
      rw [total, show 2 + (decimal w + total ws) = decimal w + (2 + total ws) by omega]
      calc
        _ = (decimal w % 100 + (2 + total ws) % 100) % 100 := Nat.add_mod ..
        _ = (decimal w % 100 + k % 100) % 100 := by rw [ht]
        _ = _ := by
          simpa only [Nat.mod_mod] using (Nat.add_mod (decimal w % 100) k 100).symm
    rw [hstep]
    rcases hr with hr | hr
    · rw [hr]
      simp only [List.length_cons, count22, hr, show 12 ≠ 22 by decide, if_false, zero_add]
      congr 1
      dsimp [k]
      omega
    · rw [hr]
      simp only [List.length_cons, count22, hr, if_true]
      congr 1
      dsimp [k]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a135255_c2.main := by
  intro ws h v hd he
  change decimal v = 2 + total ws at he
  have hp := totalPositive ws
  have hv : 2 ≤ v.length := by
    cases v with
    | nil => exact (hd.1 rfl).elim
    | cons a p =>
      cases p with
      | nil =>
        have ha := hd.2 a (by simp)
        simp [decimal] at he
        omega
      | cons b q => simp
  have hr := totalResidue ws h
  rw [← he] at hr
  obtain ⟨p, a, b, rfl⟩ := splitTwo v hv
  have ha := hd.2 a (by simp)
  have hb := hd.2 b (by simp)
  rw [snocDecimal, snocDecimal] at hr
  have hend :
      (3 + 12 * ws.length + 10 * count22 ws) % 100 = 11 ∨
      (3 + 12 * ws.length + 10 * count22 ws) % 100 = 21 := by
    omega
  refine ⟨?_, hend⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  omega
