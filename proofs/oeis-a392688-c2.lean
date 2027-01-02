import OMAStatements.S_oeis_a392688_c2
import Mathlib

open OMA.S_oeis_a392688_c2

private theorem value_inj_digits (a b : List Nat)
    (hlen : a.length = b.length) (ha : valid a) (hb : valid b)
    (hv : value a = value b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all
  | cons d ds ih =>
    cases b with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      change d < 10 ∧ valid ds at ha
      change e < 10 ∧ valid es at hb
      change d + 10 * value ds = e + 10 * value es at hv
      have hd := ha.1
      have he := hb.1
      have hde : d = e := by omega
      have htail : value ds = value es := by omega
      rw [hde, ih es hlen ha.2 hb.2 htail]

private theorem value_getD (ds : List Nat) (hv : valid ds) (i : Nat) :
    (value ds / 10 ^ i) % 10 = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [value, List.getD]
  | cons d ds ih =>
    change d < 10 ∧ valid ds at hv
    have hd := hv.1
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      change (d + 10 * value ds) % 10 = d
      omega
    | succ i =>
      change ((d + 10 * value ds) / 10 ^ (i + 1)) % 10 = ds.getD i 0
      have hdiv : (d + 10 * value ds) / 10 = value ds := by omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, ih hv.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a392688_c2.main := by
  have hv : value decimal.reverse = number := by decide
  have hd : valid decimal.reverse := by
    change valid [7,4,0,8,1,1,3,5,5,8,2,6,4,1,7,9,9,3,3]
    norm_num [valid]
  refine ⟨?_, ?_, ?_⟩
  · intro ds hlen hvalid
    constructor
    · intro heq
      have hl : ds.reverse.length = decimal.reverse.length := by
        simpa [decimal] using hlen
      have hr := value_inj_digits ds.reverse decimal.reverse hl hvalid hd (heq.trans hv.symm)
      simpa using congrArg List.reverse hr
    · rintro rfl
      exact hv
  · intro i
    rw [← hv]
    exact value_getD decimal.reverse hd i
  · intro p hp x h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod (x^2 + x) number p, Nat.add_mod (x^2) x p,
      pow_two, Nat.mul_mod x x p] at hz
    have hp0 : 0 < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hx := Nat.mod_lt x hp0
    generalize x % p = r at hx hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      interval_cases r <;> norm_num [number] at hz
