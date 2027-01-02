import OMAStatements.S_oeis_a136032_c2
import Mathlib

open OMA.S_oeis_a136032_c2

private theorem np {p : Nat} (h : prime p) : Nat.Prime p := by
  first
  | exact Nat.prime_def.mpr h
  | rw [Nat.prime_def_lt]
    exact ⟨h.1, fun d hd hdvd => (h.2 d hdvd).resolve_right (by omega)⟩

private theorem eq_of_prime_dvd {p x : Nat} (hp : prime p)
    (hx : prime x) (h : p ∣ x) : p = x :=
  (hx.2 p h).resolve_left (by have := hp.1; omega)

private theorem dvd_prod {p : Nat} (hp : prime p) (xs : List Nat)
    (hs : ∀ x ∈ xs, prime x) : p ∣ product xs ↔ p ∈ xs := by
  induction xs with
  | nil =>
    simp [product, Nat.ne_of_gt (show 1 < p from hp.1)]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have ht : ∀ y ∈ xs, prime y := fun y hy => hs y (by simp [hy])
    change p ∣ x * product xs ↔ p ∈ x :: xs
    rw [(np hp).dvd_mul, ih ht, List.mem_cons]
    exact or_congr ⟨eq_of_prime_dvd hp hx, fun h => h ▸ dvd_refl p⟩ Iff.rfl

private theorem length_ge_distinct (xs : List Nat) : distinct xs ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [distinct, List.length_cons]
    split <;> omega

private theorem length_cons_iff (x : Nat) (xs : List Nat) :
    (x :: xs).length = distinct (x :: xs) ↔
      x ∉ xs ∧ xs.length = distinct xs := by
  have h := length_ge_distinct xs
  by_cases hx : x ∈ xs <;> simp [distinct, hx] <;> omega

private theorem squarefree_cons_iff (x : Nat) (xs : List Nat)
    (hx : prime x) (ht : ∀ y ∈ xs, prime y) :
    squarefree (product (x :: xs)) ↔ x ∉ xs ∧ squarefree (product xs) := by
  constructor
  · intro hs
    constructor
    · intro hm
      apply hs x hx
      exact Nat.mul_dvd_mul (dvd_refl x) ((dvd_prod hx xs ht).mpr hm)
    · intro p hp hd
      exact hs p hp (dvd_trans hd (by exact ⟨x, by simp [product, Nat.mul_comm]⟩))
  · rintro ⟨hn, hs⟩ p hp hd
    change p * p ∣ x * product xs at hd
    have hpos : 0 < p := by have := hp.1; omega
    have hd' : p ∣ x * product xs := dvd_trans (dvd_mul_right p p) hd
    rcases (np hp).dvd_mul.mp hd' with hpx | hpt
    · have he := eq_of_prime_dvd hp hx hpx
      subst x
      exact hn ((dvd_prod hp xs ht).mp (Nat.dvd_of_mul_dvd_mul_left hpos hd))
    · obtain ⟨k, hk⟩ := hpt
      rw [hk, ← Nat.mul_left_comm p x k] at hd
      have hpk := Nat.dvd_of_mul_dvd_mul_left hpos hd
      rcases (np hp).dvd_mul.mp hpk with hpx | hk'
      · have he := eq_of_prime_dvd hp hx hpx
        subst x
        exact hn ((dvd_prod hp xs ht).mp ⟨k, hk⟩)
      · exact hs p hp (hk.symm ▸ Nat.mul_dvd_mul (dvd_refl p) hk')

private theorem distinct_iff (xs : List Nat) (hs : ∀ x ∈ xs, prime x) :
    xs.length = distinct xs ↔ squarefree (product xs) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, distinct, product, true_iff]
    intro p hp hd
    have h : p ∣ 1 := dvd_trans (dvd_mul_right p p) hd
    have := hp.1
    have := Nat.dvd_one.mp h
    omega
  | cons x xs ih =>
    have hx := hs x (by simp)
    have ht : ∀ y ∈ xs, prime y := fun y hy => hs y (by simp [hy])
    rw [length_cons_iff, squarefree_cons_iff x xs hx ht, ih ht]

theorem OMA.solution : type_of% @OMA.S_oeis_a136032_c2.main := by
  intro q hq hc ps hs hprod
  obtain ⟨k, hk⟩ : ∃ k, q = 2 + k := ⟨q - 2, by have := hq.1; omega⟩
  have hpow : 2 ^ q = 4 * 2 ^ k := by rw [hk, pow_add]; rfl
  have hpos : 0 < (2 : Nat) ^ k := by positivity
  have hn : 1 < 2 ^ q - 1 := by omega
  refine ⟨?_, ?_, hprod ▸ distinct_iff ps hs⟩
  · cases ps with
    | nil => simp [product] at hprod; omega
    | cons x xs =>
      cases xs with
      | nil =>
        have hx := hs x (by simp)
        simp [product] at hprod
        exact (hc (hprod ▸ hx)).elim
      | cons y ys => simp
  · intro hl
    obtain ⟨x, y, rfl⟩ : ∃ x y, ps = [x, y] := by
      cases ps with
      | nil => simp at hl
      | cons x xs =>
        cases xs with
        | nil => simp at hl
        | cons y ys =>
          cases ys with
          | nil => exact ⟨x, y, rfl⟩
          | cons z zs => simp at hl
    have hxy : x ≠ y := by
      rintro rfl
      have hm : (2 ^ q - 1) % 4 = 3 := by omega
      simp [product] at hprod
      rw [← hprod, Nat.mul_mod] at hm
      have hh : x % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases x % 4 <;> norm_num at hm
    have he : ([x, y] : List Nat).length = distinct [x, y] := by
      simp [distinct, hxy]
    exact hprod ▸ (distinct_iff [x, y] hs).mp he
