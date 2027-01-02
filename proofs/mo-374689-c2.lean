import OMAStatements.S_mo_374689_c2
import Mathlib

open OMA.S_mo_374689_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_374689_c2.main := by
  have rank_mem : ∀ (k : ℕ), 0 < k →
      0 < rankOfApparition k ∧ k ∣ Nat.fib (rankOfApparition k) := by
    intro k hk
    haveI : NeZero k := ⟨by omega⟩
    let T : Equiv.Perm (ZMod k × ZMod k) :=
      { toFun := fun v => (v.2, v.1 + v.2)
        invFun := fun v => (v.2 - v.1, v.1)
        left_inv := by
          intro v
          rcases v with ⟨x, y⟩
          simp
        right_inv := by
          intro v
          rcases v with ⟨x, y⟩
          simp }
    have hiter : ∀ n : ℕ,
        ((T ^ n) (0, 1)).1 = (Nat.fib n : ZMod k) ∧
        ((T ^ n) (0, 1)).2 = (Nat.fib (n + 1) : ZMod k) := by
      intro n
      induction n with
      | zero => simp [Nat.fib]
      | succ n ih =>
          simp only [pow_succ', Equiv.Perm.mul_apply]
          constructor
          · change ((T ^ n) (0, 1)).2 = (Nat.fib (n + 1) : ZMod k)
            exact ih.2
          · change ((T ^ n) (0, 1)).1 + ((T ^ n) (0, 1)).2 =
                (Nat.fib (n + 1 + 1) : ZMod k)
            rw [ih.1, ih.2]
            rw [← Nat.cast_add, ← Nat.fib_add_two]
    let n := orderOf T
    have hnpos : 0 < n := orderOf_pos T
    have hpow : T ^ n = 1 := pow_orderOf_eq_one T
    have hpair : (T ^ n) (0, 1) = (0, 1) := by
      rw [hpow]
      rfl
    have hzero : (Nat.fib n : ZMod k) = 0 := by
      have h := (hiter n).1
      rw [hpair] at h
      exact h.symm
    have hdvd : k ∣ Nat.fib n := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact hzero
    have hmem : n ∈ {m : ℕ | 0 < m ∧ k ∣ Nat.fib m} := ⟨hnpos, hdvd⟩
    have hnonempty : ({m : ℕ | 0 < m ∧ k ∣ Nat.fib m}).Nonempty := ⟨n, hmem⟩
    have hrank := Nat.sInf_mem hnonempty
    simpa [rankOfApparition] using hrank

  have cassini : ∀ (m n : ℕ),
      (Nat.fib (n + 2) : ZMod m) * (Nat.fib n : ZMod m) -
        (Nat.fib (n + 1) : ZMod m) ^ 2 =
          (-1 : ZMod m) ^ (n + 1) := by
    intro m n
    induction n with
    | zero => simp [Nat.fib]
    | succ n ih =>
        have h1nat := Nat.fib_add_two (n := n + 1)
        have h1 : (Nat.fib (n + 3) : ZMod m) =
            (Nat.fib (n + 1) : ZMod m) + (Nat.fib (n + 2) : ZMod m) := by
          have h1nat' : Nat.fib (n + 3) =
              Nat.fib (n + 1) + Nat.fib (n + 2) := by
            simpa [show n + 1 + 2 = n + 3 by omega,
              show n + 1 + 1 = n + 2 by omega] using h1nat
          rw [h1nat']
          push_cast
          rfl
        have h2 : (Nat.fib (n + 2) : ZMod m) =
            (Nat.fib n : ZMod m) + (Nat.fib (n + 1) : ZMod m) := by
          rw [Nat.fib_add_two]
          push_cast
          rfl
        have hpow : (-1 : ZMod m) ^ (n + 2) =
            -((-1 : ZMod m) ^ (n + 1)) := by
          rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
          ring
        rw [h1]
        rw [hpow]
        rw [← ih]
        rw [h2]
        ring

  have fib_prev_sq : ∀ (k α : ℕ), 0 < α → k ∣ Nat.fib α →
      (Nat.fib (α - 1) : ZMod k) ^ 2 = (-1 : ZMod k) ^ α := by
    intro k α hα hdiv
    have hFα : (Nat.fib α : ZMod k) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hdiv
    have hrec : (Nat.fib (α + 1) : ZMod k) =
        (Nat.fib α : ZMod k) + (Nat.fib (α - 1) : ZMod k) := by
      rw [show α + 1 = (α - 1) + 2 by omega, Nat.fib_add_two]
      push_cast
      rw [show α - 1 + 1 = α by omega]
      ring
    have hcass := cassini k (α - 1)
    have hcass' : (Nat.fib (α + 1) : ZMod k) *
          (Nat.fib (α - 1) : ZMod k) -
          (Nat.fib α : ZMod k) ^ 2 = (-1 : ZMod k) ^ α := by
      have e1 : α - 1 + 2 = α + 1 := by omega
      have e2 : α - 1 + 1 = α := by omega
      rw [e1, e2] at hcass
      exact hcass
    rw [hrec, hFα] at hcass'
    simpa [pow_two] using hcass'

  have part1 : ∀ (k : ℕ) (χ : DirichletCharacter ℂ k),
      0 < k → Odd (rankOfApparition k) → χ (-1) ≠ 1 →
      χ (Nat.fib (rankOfApparition k - 1) : ZMod k) ≠ 0 ∧
        χ (Nat.fib (rankOfApparition k - 1) : ZMod k) ≠ 1 := by
    intro k χ hk hodd hχneg
    have hrank := rank_mem k hk
    let α := rankOfApparition k
    have hαpos : 0 < α := hrank.1
    have hdiv : k ∣ Nat.fib α := hrank.2
    have hx2 : (Nat.fib (α - 1) : ZMod k) ^ 2 = -1 := by
      rw [fib_prev_sq k α hαpos hdiv, hodd.neg_one_pow]
    let x : ZMod k := (Nat.fib (α - 1) : ZMod k)
    have hx2' : x ^ 2 = -1 := hx2
    have hxinv : x * (-x) = 1 := by
      calc
        x * (-x) = -(x * x) := by ring
        _ = -(x ^ 2) := by rw [pow_two]
        _ = -(-1) := by rw [hx2']
        _ = 1 := by ring
    have hprod : χ x * χ (-x) = 1 := by
      calc
        χ x * χ (-x) = χ (x * (-x)) := (χ.map_mul' x (-x)).symm
        _ = χ 1 := by rw [hxinv]
        _ = 1 := χ.map_one'
    have hχx0 : χ x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact zero_ne_one hprod
    have hχsq : (χ x) ^ 2 = χ (-1) := by
      calc
        (χ x) ^ 2 = χ x * χ x := by rw [pow_two]
        _ = χ (x * x) := (χ.map_mul' x x).symm
        _ = χ (-1) := by
          have hxneg1 : x * x = -1 := by
            rw [← pow_two]
            exact hx2'
          rw [hxneg1]
    have hχx1 : χ x ≠ 1 := by
      intro h1
      apply hχneg
      rw [← hχsq, h1]
      norm_num
    exact ⟨hχx0, hχx1⟩

  constructor
  · exact part1
  · intro p χ hp hχneg
    have hp0 : 0 < p := hp.pos
    have hrank := rank_mem p hp0
    let α := rankOfApparition p
    have hαpos : 0 < α := hrank.1
    have hdiv : p ∣ Nat.fib α := hrank.2
    rcases Nat.even_or_odd α with heven | hodd
    · haveI : Fact p.Prime := ⟨hp⟩
      have hnegpow : (-1 : ZMod p) ^ α = 1 := heven.neg_one_pow
      have hα2 : 2 ≤ α := by
        rcases heven with ⟨m, hm⟩
        omega
      have hx2 : (Nat.fib (α - 1) : ZMod p) ^ 2 = 1 := by
        rw [fib_prev_sq p α hαpos hdiv, hnegpow]
      let x : ZMod p := (Nat.fib (α - 1) : ZMod p)
      have hx2' : x ^ 2 = 1 := hx2
      have hfac : (x - 1) * (x + 1) = 0 := by
        calc
          (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
          _ = 0 := by rw [hx2']; ring
      have hcases : x = -1 ∨ x = 1 := by
        rcases mul_eq_zero.mp hfac with h | h
        · right
          calc
            x = x - 1 + 1 := by ring
            _ = 0 + 1 := by rw [h]
            _ = 1 := by ring
        · left
          calc
            x = x + 1 - 1 := by ring
            _ = 0 - 1 := by rw [h]
            _ = -1 := by ring
      have hχneg0 : χ (-1) ≠ 0 := by
        have hprod : χ (-1) * χ (-1) = 1 := by
          calc
            χ (-1) * χ (-1) = χ ((-1) * (-1)) :=
              (χ.map_mul' (-1) (-1)).symm
            _ = χ 1 := by
              rw [show (-1 : ZMod p) * (-1) = 1 by ring]
            _ = 1 := χ.map_one'
        intro h0
        rw [h0, zero_mul] at hprod
        exact zero_ne_one hprod
      rcases hcases with hcase | hcase
      · refine ⟨α - 1, ?_, ?_, ?_⟩
        · left
          omega
        · change χ x ≠ 0
          rw [hcase]
          exact hχneg0
        · change χ x ≠ 1
          rw [hcase]
          exact hχneg
      · have hFα : (Nat.fib α : ZMod p) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact hdiv
        have h' : Nat.fib α = Nat.fib (α - 2) + Nat.fib (α - 1) := by
          have h := Nat.fib_add_two (n := α - 2)
          simpa [show α - 2 + 2 = α by omega,
            show α - 2 + 1 = α - 1 by omega] using h
        have hrec2 : (Nat.fib α : ZMod p) =
            (Nat.fib (α - 1) : ZMod p) +
              (Nat.fib (α - 2) : ZMod p) := by
          rw [h']
          push_cast
          ring
        have hsum : x + (Nat.fib (α - 2) : ZMod p) = 0 := by
          change (Nat.fib (α - 1) : ZMod p) +
              (Nat.fib (α - 2) : ZMod p) = 0
          rw [← hrec2]
          exact hFα
        rw [hcase] at hsum
        have hy : (Nat.fib (α - 2) : ZMod p) = -1 := by
          calc
            (Nat.fib (α - 2) : ZMod p) =
                (1 + (Nat.fib (α - 2) : ZMod p)) - 1 := by ring
            _ = 0 - 1 := by rw [hsum]
            _ = -1 := by ring
        refine ⟨α - 2, ?_, ?_, ?_⟩
        · right
          omega
        · rw [hy]
          exact hχneg0
        · rw [hy]
          exact hχneg
    · have hres := part1 p χ hp0 hodd hχneg
      refine ⟨α - 1, ?_, hres.1, hres.2⟩
      left
      omega
