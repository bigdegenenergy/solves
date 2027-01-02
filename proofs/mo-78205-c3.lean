import OMAStatements.S_mo_78205_c3

/-!
Proof for `mo-78205-c3`.

The higher-dimensional chord-ratio characterization and uniqueness lemmas
(`Q`, `Grad`, `diag`, `off`, `expandQ`, `balance`, `outward`, `ratios`,
`necessary`, `sufficient`, `uniqueFit`) are adapted from `mo-78205-c2`.
The remaining lemmas reduce the 2D condition to explicit inequalities in
`(x, y, u, v)`, refute the tentative 2D condition `sourceNice2D` across all
branches (both sufficiency and necessity), prove that no normal-only predicate
characterizes existence for fixed positive intercepts, and establish the exact
normal-only characterizations for universal and existential positive intercepts.
-/

open OMA.S_mo_78205_c3

namespace OMA.P_mo_78205_c3

variable {d : ℕ} {x a c t : Fin d → ℝ} {u : Fin d → Fin d → ℝ}

noncomputable def Q (x a c : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j, a j * (axis x i j - c j) ^ 2

def Grad (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (a c t : Fin d → ℝ) : Prop :=
  ∀ i j, a j * (axis x i j - c j) = t i * u i j

lemma diag (g : Grad x u a c t) (i : Fin d) :
    t i * u i i = a i * (x i - c i) := by
  simpa [axis] using (g i i).symm

lemma off (g : Grad x u a c t) {i j : Fin d} (h : i ≠ j) :
    t i * u i j = a j * (-c j) := by
  simpa [axis, Ne.symm h] using (g i j).symm

lemma expandQ (i : Fin d) :
    Q x a c i = (∑ j, a j * c j ^ 2) + a i * x i * (x i - 2 * c i) := by
  have h : ∀ j, a j * (axis x i j - c j) ^ 2 =
      a j * c j ^ 2 + if j = i then a i * x i * (x i - 2 * c i) else 0 := by
    intro j
    by_cases e : j = i
    · subst j
      simp [axis]
      ring
    · simp [axis, e]
  simp only [Q, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma balance (g : Grad x u a c t) {i k : Fin d} (h : i ≠ k) :
    Q x a c i - Q x a c k = t i * chord x u i k - t k * chord x u k i := by
  rw [expandQ, expandQ, chord, chord]
  linear_combination x i * (diag g i).symm + x i * (off g h.symm).symm -
    x k * (diag g k).symm - x k * (off g h).symm

lemma outward (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, 0 < t i) (g : Grad x u a c t) (hq : ∀ i, Q x a c i = 1)
    {i k : Fin d} (h : i ≠ k) : 0 < chord x u i k := by
  have p : 0 < a i * x i ^ 2 + a k * x k ^ 2 :=
    add_pos (mul_pos (ha i) (pow_pos (hx i) _)) (mul_pos (ha k) (pow_pos (hx k) _))
  have e : 2 * (t i * chord x u i k) = a i * x i ^ 2 + a k * x k ^ 2 := by
    have b := balance g h
    rw [hq, hq] at b
    unfold chord at b ⊢
    linear_combination -b + x i * diag g i - x k * off g h +
      x k * diag g k - x i * off g h.symm
  exact pos_of_mul_pos_right (show 0 < (2 * t i) * chord x u i k by
    rw [mul_assoc, e]; exact p) (by have := ht i; positivity)

variable [NeZero d]

lemma ratios (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, 0 < t i) (g : Grad x u a c t) (hq : ∀ i, Q x a c i = 1)
    (i : Fin d) : t i = t 0 * weight x u i := by
  by_cases h : i = 0
  · simp [h, weight]
  rw [weight, if_neg h, ← mul_div_assoc, eq_div_iff (outward hx ha ht g hq h).ne']
  have b := balance g h
  rw [hq, hq] at b
  linarith

lemma necessary (hx : ∀ i, 0 < x i) {E} (he : fits x u E) : compatible x u := by
  obtain ⟨ha, hq, hn⟩ := he
  choose t ht g using hn
  have r := ratios hx ha ht g hq
  refine ⟨fun _ _ h => outward hx ha ht g hq h, ?_, ?_⟩
  · intro j i k hi hk
    apply mul_left_cancel₀ (ht 0).ne'
    rw [← mul_assoc, ← mul_assoc, ← r, ← r, off g hi, off g hk]
  · intro j i hi
    apply lt_of_mul_lt_mul_left _ (ht 0).le
    rw [← mul_assoc, ← mul_assoc, ← r, ← r, off g hi, diag g]
    exact mul_lt_mul_of_pos_left (by linarith [hx j]) (ha j)

lemma sufficient [Nontrivial (Fin d)] (hx : ∀ i, 0 < x i)
    (hu : ∀ i, ∑ j, u i j ^ 2 = 1) (hc : compatible x u) : ∃ E, fits x u E := by
  choose k hk using (fun j : Fin d => exists_ne j)
  let w := weight x u
  let b := fun j => w (k j) * u (k j) j
  let A := fun j => (w j * u j j - b j) / x j
  let C := fun j => -(b j / A j)
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases h : i = 0
    · simp [w, weight, h]
    · simpa only [w, weight, if_neg h] using
        div_pos (hc.1 0 i (Ne.symm h)) (hc.1 i 0 h)
  have ha : ∀ j, 0 < A j := fun j =>
    div_pos (sub_pos.mpr (hc.2.2 j _ (hk j))) (hx j)
  have g : Grad x u A C w := by
    intro i j
    have e : A j * (-C j) = b j := by
      simp only [C, neg_neg, mul_div_cancel₀ _ (ha j).ne']
    by_cases h : i = j
    · subst i
      have f : A j * x j = w j * u j j - b j := div_mul_cancel₀ _ (hx j).ne'
      rw [axis, if_pos rfl]
      linear_combination e + f
    · rw [axis, if_neg (Ne.symm h), zero_sub, e]
      exact hc.2.1 j _ _ (hk j) h
  let R := Q x A C 0
  have level : ∀ i, Q x A C i = R := by
    intro i
    by_cases h : i = 0
    · subst i; rfl
    apply sub_eq_zero.mp
    change Q x A C i - Q x A C 0 = 0
    rw [balance g h]
    simp [w, weight, h, div_mul_cancel₀ _ (hc.1 i 0 h).ne']
  have hr : 0 < R := by
    have nz : ∃ j, u 0 j ≠ 0 := by
      by_contra! h
      have bad := hu 0
      simp [h] at bad
    obtain ⟨j, hj⟩ := nz
    have hn : axis x 0 j - C j ≠ 0 := by
      intro h
      have f := g 0 j
      rw [h, mul_zero] at f
      have z := (mul_eq_zero.mp f.symm).resolve_left (hw 0).ne'
      exact hj z
    exact Finset.sum_pos' (fun l _ => mul_nonneg (ha l).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (ha j) (sq_pos_of_ne_zero hn)⟩
  refine ⟨(fun j => A j / R, C), fun j => div_pos (ha j) hr, ?_, ?_⟩
  · intro i
    change ∑ j, A j / R * (axis x i j - C j) ^ 2 = 1
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_eq_iff hr.ne').mpr (by rw [one_mul]; exact level i)
  · intro i
    refine ⟨w i / R, div_pos (hw i) hr, fun j => ?_⟩
    change A j / R * (axis x i j - C j) = w i / R * u i j
    rw [div_mul_eq_mul_div, g i j, div_mul_eq_mul_div]

lemma uniqueFit [Nontrivial (Fin d)] (hx : ∀ i, 0 < x i)
    {E F} (he : fits x u E) (hf : fits x u F) : E = F := by
  obtain ⟨a, c⟩ := E
  obtain ⟨b, z⟩ := F
  obtain ⟨ha, hq, hn⟩ := he
  obtain ⟨hb, hp, hm⟩ := hf
  choose t ht g using hn
  choose s hs f using hm
  change Grad x u a c t at g
  change Grad x u b z s at f
  have r := ratios hx ha ht g hq
  have v := ratios hx hb hs f hp
  have eqn (i j : Fin d) : s 0 * (t i * u i j) = t 0 * (s i * u i j) := by
    rw [r i, v i]
    ring
  have coeff (j : Fin d) : s 0 * a j = t 0 * b j := by
    obtain ⟨i, hi⟩ := exists_ne j
    have e := eqn j j
    have l := eqn i j
    rw [diag g, diag f] at e
    rw [off g hi, off f hi] at l
    apply mul_right_cancel₀ (hx j).ne'
    linear_combination e - l
  have center : c = z := by
    funext j
    obtain ⟨i, hi⟩ := exists_ne j
    have l := eqn i j
    rw [off g hi, off f hi, ← mul_assoc, ← mul_assoc, coeff] at l
    exact neg_injective (mul_left_cancel₀ (mul_ne_zero (ht 0).ne' (hb j).ne') l)
  subst z
  have scale : s 0 = t 0 := by
    calc
      s 0 = s 0 * Q x a c 0 := by rw [show Q x a c 0 = 1 from hq 0, mul_one]
      _ = t 0 * Q x b c 0 := by
        rw [Q, Q, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc, ← mul_assoc, coeff]
      _ = t 0 := by rw [show Q x b c 0 = 1 from hp 0, mul_one]
  have ab : a = b := by
    funext j
    apply mul_left_cancel₀ (ht 0).ne'
    exact scale ▸ coeff j
  rw [ab]

lemma higherDim :
    ∀ (n : ℕ) (x : Fin (n + 2) → ℝ) (u : Fin (n + 2) → Fin (n + 2) → ℝ),
      (∀ i, 0 < x i) → (∀ i, ∑ j, u i j ^ 2 = 1) →
      ((compatible x u ↔ ∃ E, fits x u E) ∧
        ∀ E F, fits x u E → fits x u F → E = F) := by
  intro n x u hx hu
  exact ⟨⟨sufficient hx hu, fun ⟨_, h⟩ => necessary hx h⟩,
    fun _ _ he hf => uniqueFit hx he hf⟩

lemma fits2_iff {x y : ℝ} {u v : Fin 2 → ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hu : ∑ j, u j ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    (∃ E, fits ![x, y] ![u, v] E) ↔
      0 < x * u 0 - y * u 1 ∧
      0 < y * v 1 - x * v 0 ∧
      2 * x * u 0 * v 0 < y * (u 0 * v 1 + u 1 * v 0) ∧
      2 * y * u 1 * v 1 < x * (u 0 * v 1 + u 1 * v 0) := by
  have hx' : ∀ i : Fin 2, 0 < ![x, y] i := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  have hu' : ∀ i : Fin 2, ∑ j, ![u, v] i j ^ 2 = 1 := Fin.forall_fin_two.mpr ⟨hu, hv⟩
  rw [← (higherDim 0 ![x, y] ![u, v] hx' hu').1]
  have hc01 : chord ![x, y] ![u, v] 0 1 = x * u 0 - y * u 1 := by simp [chord]
  have hc10 : chord ![x, y] ![u, v] 1 0 = y * v 1 - x * v 0 := by simp [chord]
  have hw0 : weight ![x, y] ![u, v] 0 = 1 := by simp [weight]
  have hw1 : weight ![x, y] ![u, v] 1 = (x * u 0 - y * u 1) / (y * v 1 - x * v 0) := by
    simp [weight, hc01, hc10]
  constructor
  · rintro ⟨h1, _, h3⟩
    have ha : 0 < x * u 0 - y * u 1 := by simpa [hc01] using h1 0 1 (by decide)
    have hb : 0 < y * v 1 - x * v 0 := by simpa [hc10] using h1 1 0 (by decide)
    have h30 : weight ![x, y] ![u, v] 1 * v 0 < weight ![x, y] ![u, v] 0 * u 0 := by
      simpa using h3 0 1 (by decide)
    have h31 : weight ![x, y] ![u, v] 0 * u 1 < weight ![x, y] ![u, v] 1 * v 1 := by
      simpa using h3 1 0 (by decide)
    rw [hw0, hw1, one_mul] at h30 h31
    have h30' : (x * u 0 - y * u 1) * v 0 < u 0 * (y * v 1 - x * v 0) := by
      have := (div_lt_iff₀ hb).mp (by simpa [div_mul_eq_mul_div] using h30)
      linarith
    have h31' : u 1 * (y * v 1 - x * v 0) < (x * u 0 - y * u 1) * v 1 := by
      have := (lt_div_iff₀ hb).mp (by simpa [div_mul_eq_mul_div] using h31)
      linarith
    refine ⟨ha, hb, ?_, ?_⟩ <;> linarith
  · rintro ⟨ha, hb, h30, h31⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i k hik
      fin_cases i <;> fin_cases k
      · exact absurd rfl hik
      · simpa [hc01] using ha
      · simpa [hc10] using hb
      · exact absurd rfl hik
    · intro j i k hij hkj
      fin_cases j <;> fin_cases i <;> fin_cases k <;> simp_all
    · intro j i hij
      fin_cases j <;> fin_cases i
      · exact absurd rfl hij
      · change weight ![x, y] ![u, v] 1 * v 0 < weight ![x, y] ![u, v] 0 * u 0
        rw [hw0, hw1, one_mul, div_mul_eq_mul_div, div_lt_iff₀ hb]
        linarith
      · change weight ![x, y] ![u, v] 0 * u 1 < weight ![x, y] ![u, v] 1 * v 1
        rw [hw0, hw1, one_mul, div_mul_eq_mul_div, lt_div_iff₀ hb]
        linarith
      · exact absurd rfl hij

lemma sum_pos_of_compat2 {x y u0 u1 v0 v1 : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (h3 : 2 * x * u0 * v0 < y * (u0 * v1 + u1 * v0))
    (h4 : 2 * y * u1 * v1 < x * (u0 * v1 + u1 * v0)) :
    0 < u0 * v1 + u1 * v0 := by
  by_contra hle
  push Not at hle
  have h3' : 0 ≤ -(y * (u0 * v1 + u1 * v0)) := by nlinarith
  have h4' : 0 ≤ -(x * (u0 * v1 + u1 * v0)) := by nlinarith
  have h3'' : -(y * (u0 * v1 + u1 * v0)) < -(2 * x * u0 * v0) := by linarith
  have h4'' : -(x * (u0 * v1 + u1 * v0)) < -(2 * y * u1 * v1) := by linarith
  have hmul : (-(y * (u0 * v1 + u1 * v0))) * (-(x * (u0 * v1 + u1 * v0))) <
      (-(2 * x * u0 * v0)) * (-(2 * y * u1 * v1)) :=
    mul_lt_mul'' h3'' h4'' h3' h4'
  have hid : (-(y * (u0 * v1 + u1 * v0))) * (-(x * (u0 * v1 + u1 * v0))) -
      (-(2 * x * u0 * v0)) * (-(2 * y * u1 * v1)) =
      x * y * (u0 * v1 - u1 * v0) ^ 2 := by ring
  have hsq : 0 ≤ x * y * (u0 * v1 - u1 * v0) ^ 2 := by positivity
  linarith

lemma refute_pos_u1 :
    ∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      0 < u 0 ∧ 0 < u 1 ∧ sourceNice2D u v ∧ ¬ ∃ E, fits ![x, y] ![u, v] E := by
  refine ⟨1, 1, ![4 / 5, 3 / 5], ![0, 1], by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]
  · refine ⟨fun _ => ⟨5 / 6, 5 / 6, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      fun h => by norm_num at h, fun h => by norm_num at h⟩
  · rw [fits2_iff (by norm_num) (by norm_num)
      (by simp [Fin.sum_univ_two]; norm_num) (by simp [Fin.sum_univ_two])]
    norm_num

lemma refute_neg_u1 :
    ∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      0 < u 0 ∧ u 1 < 0 ∧ sourceNice2D u v ∧ ¬ ∃ E, fits ![x, y] ![u, v] E := by
  refine ⟨1, 1, ![3 / 5, -4 / 5], ![4 / 5, 3 / 5], by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · refine ⟨fun h => by norm_num at h, ?_, fun h => by norm_num at h⟩
    rintro _ ⟨a, b, ha, hb, hab, _, h1⟩
    simp at h1
    linarith
  · rw [fits2_iff (by norm_num) (by norm_num)
      (by simp [Fin.sum_univ_two]; norm_num) (by simp [Fin.sum_univ_two]; norm_num)]
    norm_num

lemma refute_zero_u1 :
    ∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      0 < u 0 ∧ u 1 = 0 ∧ sourceNice2D u v ∧ ¬ ∃ E, fits ![x, y] ![u, v] E := by
  refine ⟨1, 1, ![1, 0], ![1, 0], by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · refine ⟨fun h => by norm_num at h, fun h => by norm_num at h, fun _ => by norm_num⟩
  · rw [fits2_iff (by norm_num) (by norm_num)
      (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])]
    norm_num

lemma refute_necessity :
    ∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      ¬ sourceNice2D u v ∧ ∃ E, fits ![x, y] ![u, v] E := by
  refine ⟨1, 1, ![1, 0], ![-3 / 5, 4 / 5], by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; norm_num
  · rintro ⟨_, _, h0⟩
    have hv0 := h0 (by simp)
    norm_num at hv0
  · rw [fits2_iff (by norm_num) (by norm_num)
      (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two]; norm_num)]
    norm_num

lemma no_normal_only_criterion :
    ¬ ∃ P : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop,
      ∀ (x y : ℝ) (u v : Fin 2 → ℝ),
        0 < x → 0 < y → ∑ j, u j ^ 2 = 1 → ∑ j, v j ^ 2 = 1 →
        (P u v ↔ ∃ E, fits ![x, y] ![u, v] E) := by
  rintro ⟨P, hP⟩
  let u : Fin 2 → ℝ := ![4 / 5, 3 / 5]
  let v : Fin 2 → ℝ := ![0, 1]
  have hu : ∑ j, u j ^ 2 = 1 := by simp [u, Fin.sum_univ_two]; norm_num
  have hv : ∑ j, v j ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  have hYes : ∃ E, fits ![2, 1] ![u, v] E := by
    rw [fits2_iff (by norm_num) (by norm_num) hu hv]
    simp [u, v]
    norm_num
  have hNo : ¬ ∃ E, fits ![1, 1] ![u, v] E := by
    rw [fits2_iff (by norm_num) (by norm_num) hu hv]
    simp [u, v]
    norm_num
  have hp : P u v := (hP 2 1 u v (by norm_num) (by norm_num) hu hv).mpr hYes
  exact hNo ((hP 1 1 u v (by norm_num) (by norm_num) hu hv).mp hp)

lemma forall2_iff {u v : Fin 2 → ℝ}
    (hu : ∑ j, u j ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    (∀ x y : ℝ, 0 < x → 0 < y → ∃ E, fits ![x, y] ![u, v] E) ↔
      0 ≤ u 0 ∧ u 1 ≤ 0 ∧ v 0 ≤ 0 ∧ 0 ≤ v 1 ∧ 0 < u 0 * v 1 + u 1 * v 0 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hu
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hv
  constructor
  · intro h
    have h11 := (fits2_iff one_pos one_pos hu hv).mp (h 1 1 one_pos one_pos)
    have hs : 0 < u 0 * v 1 + u 1 * v 0 :=
      sum_pos_of_compat2 one_pos one_pos h11.2.2.1 h11.2.2.2
    have hu0 : 0 ≤ u 0 := by
      by_contra hlt
      push Not at hlt
      rcases le_or_gt 0 (u 1) with hu1 | hu1
      · linarith [h11.1]
      · have hy : 0 < u 0 / (2 * u 1) := div_pos_of_neg_of_neg hlt (by linarith)
        have hxy := (fits2_iff one_pos hy hu hv).mp (h 1 (u 0 / (2 * u 1)) one_pos hy)
        have heq : u 0 / (2 * u 1) * u 1 = u 0 / 2 := by field_simp [hu1.ne]
        linarith [hxy.1]
    have hu1 : u 1 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hy : 0 < (|u 0| + 1) / u 1 := div_pos (by positivity) hgt
      have hxy := (fits2_iff one_pos hy hu hv).mp (h 1 ((|u 0| + 1) / u 1) one_pos hy)
      have heq : (|u 0| + 1) / u 1 * u 1 = |u 0| + 1 := div_mul_cancel₀ _ hgt.ne'
      have habs : u 0 ≤ |u 0| := le_abs_self (u 0)
      linarith [hxy.1]
    have hv0 : v 0 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      rcases le_or_gt (v 1) 0 with hv1 | hv1
      · linarith [h11.2.1]
      · have hy : 0 < v 0 / (2 * v 1) := div_pos hgt (by linarith)
        have hxy := (fits2_iff one_pos hy hu hv).mp (h 1 (v 0 / (2 * v 1)) one_pos hy)
        have heq : v 0 / (2 * v 1) * v 1 = v 0 / 2 := by field_simp [hv1.ne']
        linarith [hxy.2.1]
    have hv1 : 0 ≤ v 1 := by
      by_contra hlt
      push Not at hlt
      have hy : 0 < (|v 0| + 1) / (-v 1) := div_pos (by positivity) (by linarith)
      have hxy := (fits2_iff one_pos hy hu hv).mp (h 1 ((|v 0| + 1) / (-v 1)) one_pos hy)
      have heq : (|v 0| + 1) / (-v 1) * v 1 = -(|v 0| + 1) := by field_simp [hlt.ne]
      have habs : -|v 0| ≤ v 0 := neg_abs_le (v 0)
      linarith [hxy.2.1]
    exact ⟨hu0, hu1, hv0, hv1, hs⟩
  · rintro ⟨hu0, hu1, hv0, hv1, hs⟩ x y hx hy
    rw [fits2_iff hx hy hu hv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hxu : x * u 0 = 0 := by nlinarith
      have hyu : y * u 1 = 0 := by nlinarith
      have hz0 : u 0 = 0 := (mul_eq_zero.mp hxu).resolve_left hx.ne'
      have hz1 : u 1 = 0 := (mul_eq_zero.mp hyu).resolve_left hy.ne'
      rw [hz0, hz1] at hu2
      norm_num at hu2
    · by_contra hle
      push Not at hle
      have hyv : y * v 1 = 0 := by nlinarith
      have hxv : x * v 0 = 0 := by nlinarith
      have hz0 : v 0 = 0 := (mul_eq_zero.mp hxv).resolve_left hx.ne'
      have hz1 : v 1 = 0 := (mul_eq_zero.mp hyv).resolve_left hy.ne'
      rw [hz0, hz1] at hv2
      norm_num at hv2
    · have : u 0 * v 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hv0
      nlinarith
    · have : u 1 * v 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu1 hv1
      nlinarith

lemma exists2_iff {u v : Fin 2 → ℝ}
    (hu : ∑ j, u j ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∃ E, fits ![x, y] ![u, v] E) ↔
      0 < u 0 * v 1 + u 1 * v 0 ∧
      (0 ≤ u 1 → u 1 * v 0 < u 0 * v 1) ∧
      (u 0 ≤ 0 → u 0 * v 1 < u 1 * v 0) := by
  constructor
  · rintro ⟨x, y, hx, hy, hE⟩
    obtain ⟨h1, h2, h3, h4⟩ := (fits2_iff hx hy hu hv).mp hE
    have hs : 0 < u 0 * v 1 + u 1 * v 0 := sum_pos_of_compat2 hx hy h3 h4
    refine ⟨hs, ?_, ?_⟩
    · intro hu1
      have hu0 : 0 < u 0 := by nlinarith
      rcases lt_or_ge 0 (v 1) with hv1 | hv1
      · nlinarith
      · have hv0 : v 0 < 0 := by nlinarith
        nlinarith
    · intro hu0
      have hu1 : u 1 < 0 := by nlinarith
      rcases lt_or_ge (v 1) 0 with hv1 | hv1
      · nlinarith
      · nlinarith
  · rintro ⟨hs, hpos, hneg⟩
    set s := u 0 * v 1 + u 1 * v 0 with hs_def
    have mk_r : ∀ r : ℝ, 0 < r →
        r * u 1 < u 0 → v 0 < r * v 1 → 2 * u 0 * v 0 < r * s → 2 * r * u 1 * v 1 < s →
        ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∃ E, fits ![x, y] ![u, v] E := by
      intro r hr h1 h2 h3 h4
      refine ⟨1, r, one_pos, hr, ?_⟩
      rw [fits2_iff one_pos hr hu hv]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    rcases lt_trichotomy (u 1) 0 with hu1 | hu1 | hu1
    · rcases lt_trichotomy (u 0) 0 with hu0 | hu0 | hu0
      · have hdet : u 0 * v 1 < u 1 * v 0 := hneg hu0.le
        have hv0 : v 0 < 0 := by nlinarith
        rcases lt_or_ge (v 1) 0 with hv1 | hv1
        · let lo := max ((-u 0) / (-u 1)) (2 * u 0 * v 0 / s)
          let hi := min ((-v 0) / (-v 1)) (s / (2 * u 1 * v 1))
          have h11 : (-u 0) / (-u 1) < (-v 0) / (-v 1) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]
            linarith
          have h12 : (-u 0) / (-u 1) < s / (2 * u 1 * v 1) := by
            rw [div_lt_div_iff₀ (by linarith) (by nlinarith)]
            nlinarith
          have h21 : 2 * u 0 * v 0 / s < (-v 0) / (-v 1) := by
            rw [div_lt_div_iff₀ hs (by linarith)]
            nlinarith
          have h22 : 2 * u 0 * v 0 / s < s / (2 * u 1 * v 1) := by
            rw [div_lt_div_iff₀ hs (by nlinarith)]
            have hsq : 0 < (u 1 * v 0 - u 0 * v 1) ^ 2 := sq_pos_of_pos (by linarith)
            nlinarith
          have hlohi : lo < hi := lt_min (max_lt h11 h21) (max_lt h12 h22)
          let r := (lo + hi) / 2
          have hlo_r : lo < r := by dsimp only [r]; linarith
          have hr_hi : r < hi := by dsimp only [r]; linarith
          have hlo_pos : 0 < lo := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (le_max_left _ _)
          have hr : 0 < r := lt_trans hlo_pos hlo_r
          refine mk_r r hr ?_ ?_ ?_ ?_
          · have := (div_lt_iff₀ (show 0 < -u 1 by linarith)).mp
              (lt_of_le_of_lt (le_max_left _ _) hlo_r)
            linarith
          · have := (lt_div_iff₀ (show 0 < -v 1 by linarith)).mp
              (lt_of_lt_of_le hr_hi (min_le_left _ _))
            linarith
          · exact (div_lt_iff₀ hs).mp (lt_of_le_of_lt (le_max_right _ _) hlo_r)
          · have := (lt_div_iff₀ (show 0 < 2 * u 1 * v 1 by nlinarith)).mp
              (lt_of_lt_of_le hr_hi (min_le_right _ _))
            linarith
        · let r := max (u 0 / u 1) (2 * u 0 * v 0 / s) + 1
          have hr : 0 < r := by
            dsimp only [r]
            have : 0 < u 0 / u 1 := div_pos_of_neg_of_neg hu0 hu1
            linarith [le_max_left (u 0 / u 1) (2 * u 0 * v 0 / s)]
          have hr1 : u 0 / u 1 < r := by
            dsimp only [r]; linarith [le_max_left (u 0 / u 1) (2 * u 0 * v 0 / s)]
          have hr3 : 2 * u 0 * v 0 / s < r := by
            dsimp only [r]; linarith [le_max_right (u 0 / u 1) (2 * u 0 * v 0 / s)]
          refine mk_r r hr ?_ ?_ ?_ ?_
          · exact (div_lt_iff_of_neg hu1).mp hr1
          · nlinarith
          · exact (div_lt_iff₀ hs).mp hr3
          · have : u 1 * v 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu1.le hv1
            nlinarith
      · have hv0 : v 0 < 0 := by
          have hs0 : s = u 1 * v 0 := by rw [hs_def, hu0, zero_mul, zero_add]
          nlinarith
        rcases lt_or_ge (v 1) 0 with hv1 | hv1
        · let r := min (v 0 / v 1) (s / (2 * u 1 * v 1)) / 2
          have hm1 : 0 < v 0 / v 1 := div_pos_of_neg_of_neg hv0 hv1
          have hm2 : 0 < s / (2 * u 1 * v 1) := div_pos hs (by nlinarith)
          have hr : 0 < r := half_pos (lt_min hm1 hm2)
          have hr2 : r < v 0 / v 1 := by
            dsimp only [r]
            have : min (v 0 / v 1) (s / (2 * u 1 * v 1)) ≤ v 0 / v 1 := min_le_left _ _
            linarith [lt_min hm1 hm2]
          have hr4 : r < s / (2 * u 1 * v 1) := by
            dsimp only [r]
            have : min (v 0 / v 1) (s / (2 * u 1 * v 1)) ≤ s / (2 * u 1 * v 1) := min_le_right _ _
            linarith [lt_min hm1 hm2]
          refine mk_r r hr ?_ ?_ ?_ ?_
          · nlinarith
          · exact (lt_div_iff_of_neg hv1).mp hr2
          · rw [hu0]; nlinarith
          · have := (lt_div_iff₀ (show 0 < 2 * u 1 * v 1 by nlinarith)).mp hr4
            linarith
        · refine mk_r 1 one_pos ?_ ?_ ?_ ?_
          · linarith
          · linarith
          · rw [hu0]; nlinarith
          · nlinarith
      · rcases lt_trichotomy (v 1) 0 with hv1 | hv1 | hv1
        · have hv0 : v 0 < 0 := by nlinarith
          let r := min (v 0 / v 1) (s / (2 * u 1 * v 1)) / 2
          have hm1 : 0 < v 0 / v 1 := div_pos_of_neg_of_neg hv0 hv1
          have hm2 : 0 < s / (2 * u 1 * v 1) := div_pos hs (by nlinarith)
          have hr : 0 < r := half_pos (lt_min hm1 hm2)
          have hr2 : r < v 0 / v 1 := by
            dsimp only [r]
            have : min (v 0 / v 1) (s / (2 * u 1 * v 1)) ≤ v 0 / v 1 := min_le_left _ _
            linarith [lt_min hm1 hm2]
          have hr4 : r < s / (2 * u 1 * v 1) := by
            dsimp only [r]
            have : min (v 0 / v 1) (s / (2 * u 1 * v 1)) ≤ s / (2 * u 1 * v 1) := min_le_right _ _
            linarith [lt_min hm1 hm2]
          refine mk_r r hr ?_ ?_ ?_ ?_
          · nlinarith
          · exact (lt_div_iff_of_neg hv1).mp hr2
          · nlinarith
          · have := (lt_div_iff₀ (show 0 < 2 * u 1 * v 1 by nlinarith)).mp hr4
            linarith
        · have hv0 : v 0 < 0 := by
            have hs0 : s = u 1 * v 0 := by rw [hs_def, hv1, mul_zero, zero_add]
            nlinarith
          refine mk_r 1 one_pos ?_ ?_ ?_ ?_
          · linarith
          · rw [hv1]; linarith
          · nlinarith
          · rw [hv1]; linarith
        · let r := max 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s)) + 1
          have hr : 0 < r := by
            dsimp only [r]; linarith [le_max_left 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s))]
          have hr2 : v 0 / v 1 < r := by
            dsimp only [r]
            linarith [le_max_left (v 0 / v 1) (2 * u 0 * v 0 / s),
              le_max_right 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s))]
          have hr3 : 2 * u 0 * v 0 / s < r := by
            dsimp only [r]
            linarith [le_max_right (v 0 / v 1) (2 * u 0 * v 0 / s),
              le_max_right 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s))]
          refine mk_r r hr ?_ ?_ ?_ ?_
          · nlinarith
          · exact (div_lt_iff₀ hv1).mp hr2
          · exact (div_lt_iff₀ hs).mp hr3
          · have : u 1 * v 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu1.le hv1.le
            nlinarith
    · have hu0 : 0 < u 0 := by
        by_contra hle
        push Not at hle
        linarith [hpos hu1.ge, hneg hle]
      have hv1 : 0 < v 1 := by
        have hs0 : s = u 0 * v 1 := by rw [hs_def, hu1, zero_mul, add_zero]
        nlinarith
      let r := max 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s)) + 1
      have hr : 0 < r := by
        dsimp only [r]; linarith [le_max_left 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s))]
      have hr2 : v 0 / v 1 < r := by
        dsimp only [r]
        linarith [le_max_left (v 0 / v 1) (2 * u 0 * v 0 / s),
          le_max_right 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s))]
      have hr3 : 2 * u 0 * v 0 / s < r := by
        dsimp only [r]
        linarith [le_max_right (v 0 / v 1) (2 * u 0 * v 0 / s),
          le_max_right 1 (max (v 0 / v 1) (2 * u 0 * v 0 / s))]
      refine mk_r r hr ?_ ?_ ?_ ?_
      · rw [hu1]; linarith
      · exact (div_lt_iff₀ hv1).mp hr2
      · exact (div_lt_iff₀ hs).mp hr3
      · rw [hu1]; linarith
    · have hu0 : 0 < u 0 := by
        by_contra hle
        push Not at hle
        linarith [hpos hu1.le, hneg hle]
      have hdet : u 1 * v 0 < u 0 * v 1 := hpos hu1.le
      have hv1 : 0 < v 1 := by nlinarith
      let lo := max 0 (max (v 0 / v 1) (2 * u 0 * v 0 / s))
      let hi := min (u 0 / u 1) (s / (2 * u 1 * v 1))
      have h01 : 0 < u 0 / u 1 := div_pos hu0 hu1
      have h02 : 0 < s / (2 * u 1 * v 1) := div_pos hs (by positivity)
      have h11 : v 0 / v 1 < u 0 / u 1 := by
        rw [div_lt_div_iff₀ hv1 hu1]
        linarith
      have h12 : v 0 / v 1 < s / (2 * u 1 * v 1) := by
        rw [div_lt_div_iff₀ hv1 (by positivity)]
        nlinarith
      have h21 : 2 * u 0 * v 0 / s < u 0 / u 1 := by
        rw [div_lt_div_iff₀ hs hu1]
        nlinarith
      have h22 : 2 * u 0 * v 0 / s < s / (2 * u 1 * v 1) := by
        rw [div_lt_div_iff₀ hs (by positivity)]
        have hsq : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      have hlohi : lo < hi :=
        lt_min (max_lt h01 (max_lt h11 h21)) (max_lt h02 (max_lt h12 h22))
      let r := (lo + hi) / 2
      have hlo_r : lo < r := by dsimp only [r]; linarith
      have hr_hi : r < hi := by dsimp only [r]; linarith
      have hr : 0 < r := lt_of_le_of_lt (le_max_left _ _) hlo_r
      refine mk_r r hr ?_ ?_ ?_ ?_
      · exact (lt_div_iff₀ hu1).mp (lt_of_lt_of_le hr_hi (min_le_left _ _))
      · exact (div_lt_iff₀ hv1).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlo_r)
      · exact (div_lt_iff₀ hs).mp (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlo_r)
      · have := (lt_div_iff₀ (show 0 < 2 * u 1 * v 1 by positivity)).mp
          (lt_of_lt_of_le hr_hi (min_le_right _ _))
        linarith

end OMA.P_mo_78205_c3

open OMA.P_mo_78205_c3

theorem OMA.solution : type_of% @OMA.S_mo_78205_c3.main :=
  ⟨higherDim,
   refute_pos_u1,
   refute_neg_u1,
   refute_zero_u1,
   refute_necessity,
   no_normal_only_criterion,
   fun _ _ hu hv => forall2_iff hu hv,
   fun _ _ hu hv => exists2_iff hu hv⟩
