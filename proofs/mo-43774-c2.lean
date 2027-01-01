import OMAStatements.S_mo_43774_c2

open OMA.S_mo_43774_c2

private theorem square_mod_two (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem half_coordinate (a : ℤ) (r : ℤ)
    (h : a % 2 = r) :
    (a : ℚ) / 2 = ((a / 2 : ℤ) : ℚ) + (r : ℚ) / 2 := by
  have ha : a = 2 * (a / 2) + r := by omega
  have hq : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) + (r : ℚ) := by exact_mod_cast ha
  linarith

private theorem inverse_lattice (a b c : ℤ)
    (h : (a + b - c) % 2 = 0) :
    AllIntOrAllHalf ((c : ℚ) / 2, ((a : ℚ) + b) / 2, ((a : ℚ) - b) / 2) := by
  have hr : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hab : (a + b) % 2 = c % 2 := by omega
  have hsub : (a - b) % 2 = c % 2 := by omega
  have hc := half_coordinate c (c % 2) rfl
  have hp := half_coordinate (a + b) (c % 2) hab
  have hm := half_coordinate (a - b) (c % 2) hsub
  push_cast at hp hm
  rcases hr with hr | hr
  · left
    refine ⟨c / 2, (a + b) / 2, (a - b) / 2, ?_⟩
    simp [hr] at hc hp hm
    rw [hc, hp, hm] <;> simp only [one_div]
  · right
    refine ⟨c / 2, (a + b) / 2, (a - b) / 2, ?_⟩
    simp [hr] at hc hp hm
    rw [hc, hp, hm] <;> simp only [one_div]

private def inverse_map (n : ℕ) (w : threeSq (2 * n)) : reps n := by
  obtain ⟨⟨a, b, c⟩, hw⟩ := w
  change a ^ 2 + b ^ 2 + c ^ 2 = ((2 * n : ℕ) : ℤ) at hw
  push_cast at hw
  refine ⟨((c : ℚ) / 2, ((a : ℚ) + b) / 2, ((a : ℚ) - b) / 2), ?_⟩
  constructor
  · apply inverse_lattice
    have ha := square_mod_two a
    have hb := square_mod_two b
    have hc := square_mod_two c
    omega
  · change 2 * ((c : ℚ) / 2) ^ 2 + (((a : ℚ) + b) / 2) ^ 2 +
      (((a : ℚ) - b) / 2) ^ 2 = (n : ℚ)
    have hq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = 2 * (n : ℚ) := by
      exact_mod_cast hw
    linear_combination hq / 2

private theorem inverse_injective (n : ℕ) : Function.Injective (inverse_map n) := by
  rintro ⟨⟨a, b, c⟩, ha⟩ ⟨⟨d, e, f⟩, hd⟩ h
  have hc : (c : ℚ) / 2 = (f : ℚ) / 2 := congrArg (fun v : reps n => v.val.1) h
  have hp : ((a : ℚ) + b) / 2 = ((d : ℚ) + e) / 2 :=
    congrArg (fun v : reps n => v.val.2.1) h
  have hm : ((a : ℚ) - b) / 2 = ((d : ℚ) - e) / 2 :=
    congrArg (fun v : reps n => v.val.2.2) h
  have h₁ : (a : ℚ) = (d : ℚ) := by linarith
  have h₂ : (b : ℚ) = (e : ℚ) := by linarith
  have h₃ : (c : ℚ) = (f : ℚ) := by linarith
  have h₁' : a = d := by exact_mod_cast h₁
  have h₂' : b = e := by exact_mod_cast h₂
  have h₃' : c = f := by exact_mod_cast h₃
  apply Subtype.ext
  simp [h₁', h₂', h₃']

private theorem inverse_surjective (n : ℕ) : Function.Surjective (inverse_map n) := by
  rintro ⟨v, hv⟩
  change AllIntOrAllHalf v ∧ 2 * v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℚ) at hv
  obtain ⟨⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩, hn⟩ := hv
  · refine ⟨⟨(b + c, b - c, 2 * a), ?_⟩, ?_⟩
    · change (b + c) ^ 2 + (b - c) ^ 2 + (2 * a) ^ 2 = ((2 * n : ℕ) : ℤ)
      apply Int.cast_injective (α := ℚ)
      push_cast
      change 2 * (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = (n : ℚ) at hn
      linear_combination 2 * hn
    · apply Subtype.ext
      change (((2 * a : ℤ) : ℚ) / 2, (((b + c : ℤ) : ℚ) + ((b - c : ℤ) : ℚ)) / 2,
        (((b + c : ℤ) : ℚ) - ((b - c : ℤ) : ℚ)) / 2) = ((a : ℚ), (b : ℚ), (c : ℚ))
      push_cast
      simp only [Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
  · refine ⟨⟨(b + c + 1, b - c, 2 * a + 1), ?_⟩, ?_⟩
    · change (b + c + 1) ^ 2 + (b - c) ^ 2 + (2 * a + 1) ^ 2 = ((2 * n : ℕ) : ℤ)
      apply Int.cast_injective (α := ℚ)
      push_cast
      change 2 * ((a : ℚ) + 1 / 2) ^ 2 + ((b : ℚ) + 1 / 2) ^ 2 +
        ((c : ℚ) + 1 / 2) ^ 2 = (n : ℚ) at hn
      linear_combination 2 * hn
    · apply Subtype.ext
      change (((2 * a + 1 : ℤ) : ℚ) / 2,
        (((b + c + 1 : ℤ) : ℚ) + ((b - c : ℤ) : ℚ)) / 2,
        (((b + c + 1 : ℤ) : ℚ) - ((b - c : ℤ) : ℚ)) / 2) =
        ((a : ℚ) + 1 / 2, (b : ℚ) + 1 / 2, (c : ℚ) + 1 / 2)
      push_cast
      simp only [Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩

private theorem three_finite (m : ℕ) : (threeSq m).Finite := by
  let I := Set.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)
  have hI : I.Finite := Set.finite_Icc _ _
  refine (hI.prod (hI.prod hI)).subset ?_
  rintro ⟨a, b, c⟩ h
  change a ^ 2 + b ^ 2 + c ^ 2 = (m : ℤ) at h
  have hm : 0 ≤ (m : ℤ) := by positivity
  have bound (x : ℤ) (hx : x ^ 2 ≤ (m : ℤ)) : x ∈ I := by
    change -((m : ℤ) + 1) ≤ x ∧ x ≤ (m : ℤ) + 1
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  exact ⟨bound a (by nlinarith [sq_nonneg b, sq_nonneg c]),
    bound b (by nlinarith [sq_nonneg a, sq_nonneg c]),
    bound c (by nlinarith [sq_nonneg a, sq_nonneg b])⟩

theorem OMA.solution : type_of% @OMA.S_mo_43774_c2.main := by
  intro n
  have h := three_finite (2 * n)
  let e := Equiv.ofBijective (inverse_map n) ⟨inverse_injective n, inverse_surjective n⟩
  letI : Finite (threeSq (2 * n)) := h
  letI : Finite (reps n) := Finite.of_injective e.symm e.symm.injective
  exact ⟨Set.toFinite _, h, Nat.card_congr e.symm⟩
