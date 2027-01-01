import OMAStatements.S_e_congest_sssp
import Mathlib
-- Source: https://github.com/naokikitamura/congest-exact-sssp-lower-bound/tree/77f7ec6879df2aea87aba899dacbbd497627fc7f
-- Credit: naokikitamura (naokikitamura/congest-exact-sssp-lower-bound), licence Apache-2.0

namespace OMA.P_e_congest_sssp

namespace AtlasA
abbrev Bits := List Bool
def pack (x : Bits) : Bits := List.replicate x.length true ++ false :: x

def tuple (xs : List Bits) := xs.flatMap pack
def bin (n : Nat) : Bits := (List.range (n.log2+1)).reverse.map n.testBit

def logSize (n : Nat) := (n+1).log2+1

def natListCode (w : List Nat) := tuple (w.map bin)
abbrev V (n : Nat) := Fin n
abbrev Graph (n : Nat) := V n → V n → Bool
def simple {n} (g : Graph n) := (∀ i, g i i=false) ∧ ∀ i j, g i j=g j i

def walk {n} (g : Graph n) (s t : V n) (vs : List (V n)) :=
  (s::vs).getLast?=some t ∧ (s::vs).IsChain (fun a b => g a b = true)
def reachable {n} (g : Graph n) (s t : V n) := ∃ vs, walk g s t vs
def connected {n} (g : Graph n) := ∀ i j, reachable g i j
noncomputable def distance {n} (g : Graph n) (i j : V n) : Nat := sInf {d | ∃ p, walk g i j p ∧ p.length=d}
structure NodeReply where
  state : Bits
  send : List Bits
  answer : Option Bits
structure LocalProc where
  act : Bits → List Bits → (Nat → Bool) → NodeReply
structure Net (n : Nat) where
  g : Graph n
  ports : Fin n → List (Fin n)
  valid : ∀ i, (ports i).Nodup ∧ ∀ j, j ∈ ports i ↔ g i j=true
abbrev Coins (n : Nat) := Nat → Fin n → Nat → Bool
def capMessage (width : Option Nat) (w : Bits) := match width with | none => w | some b => w.take b
def localAt {n} (A : LocalProc) (N : Net n) (init : Fin n → Bits) (w : Option Nat) (coins : Coins n) :
    Nat → Fin n → NodeReply
  | 0, i => A.act (init i) [] (coins 0 i)
  | t+1,i =>
    let last := localAt A N init w coins t
    match (last i).answer with
    | some y => ⟨[],[],some y⟩
    | none =>
      let inbox := (N.ports i).map fun j => capMessage w ((last j).send.getD ((N.ports j).idxOf i) [])
      A.act (last i).state inbox (coins (t+1) i)
def byRound {n} (A : LocalProc) (N : Net n) (init : Fin n → Bits) (w : Option Nat) (T : Nat)
    (ok : (Fin n → Bits) → Prop) (coins : Coins n) :=
  ∃ y, (∀ i, (localAt A N init w coins T i).answer=some (y i)) ∧ ok y
def probable {n} (T : Nat) (event : Coins n → Prop) (p : ℚ) := by
  classical
  exact ∃ q : Nat, let ext := fun (b : Fin (T+1) → Fin n → Fin q → Bool) =>
      fun (t : Nat) (i : Fin n) (j : Nat) => if h : t<T+1 ∧ j<q then b ⟨t,h.1⟩ i ⟨j,h.2⟩ else false
    (∀ (coins : Coins n), event coins ↔ event (ext (fun t i j => coins t.val i j.val))) ∧
    (Nat.card {b : Fin (T+1) → Fin n → Fin q → Bool // event (ext b)} : ℚ) ≥
      p * Nat.card (Fin (T+1) → Fin n → Fin q → Bool)
def protocol {n} (A : LocalProc) (N : Net n) (init : Fin n → Bits) (w : Option Nat) (T : Nat)
    (p : ℚ) (ok : (Fin n → Bits) → Prop) :=
  (∀ coins, byRound A N init w T (fun _ => True) coins) ∧ probable T (byRound A N init w T ok) p
def arcList {n} (g : Graph n) := (List.finRange n).flatMap fun i =>
  (List.finRange n).filterMap fun j => if g i j then some (i,j) else none
def idOK {n} (id : Fin n → Nat) := Function.Injective id ∧ ∀ i, 1 ≤ id i ∧ id i ≤ n^2
noncomputable def diameter {n} (g : Graph n) := sSup {k : Nat | ∃ i j, k=distance g i j}
noncomputable def weightedDist {n} (g : Graph n) (w : Fin n → Fin n → Nat) (i j : Fin n) :=
  sInf {k : Nat | ∃ v, walk g i j v ∧ k=(((i::v).zip v).map fun (a,b) => w a b).sum}
def weightedInput {n} (N : Net n) (id : Fin n → Nat) (w : Fin n → Fin n → Nat) (params : List Nat) (i : Fin n) :=
  natListCode ([n,id i]++params++[(N.ports i).length]++(N.ports i).flatMap fun j => [id j,w i j])
def weightsOK {n} (b : Nat) (g : Graph n) (w : Fin n → Fin n → Nat) := ∀ i j, g i j=true → w i j=w j i ∧ w i j≤n^b
end AtlasA

section

namespace Reach285.Schedule
noncomputable section
open scoped BigOperators

structure State where
  r : Nat
  D : Nat → Nat

def Valid (s : State) : Prop := 0 < s.r ∧ Antitone s.D

def stopped (k : Nat) (s : State) : Prop := s.r = 1 ∨ k ≤ s.D (s.r-1)

def live (k : Nat) (s : State) : Prop := 1 < s.r ∧ s.D (s.r-1) < k

theorem stopped_or_live {k : Nat} {s : State} (hs : Valid s) :
    stopped k s ∨ live k s := by
  unfold stopped live
  by_cases hr : s.r = 1
  · exact Or.inl (Or.inl hr)
  · by_cases hd : k ≤ s.D (s.r-1)
    · exact Or.inl (Or.inr hd)
    · exact Or.inr ⟨by have := hs.1; omega, by omega⟩

theorem not_stopped_live {k : Nat} {s : State} (hs : Valid s) (h : ¬ stopped k s) :
    live k s := (stopped_or_live hs).resolve_left h

def w (D : Nat → Nat) (i : Nat) : ℚ := (1/2)^D i

def weightSum (D : Nat → Nat) (m : Nat) : ℚ :=
  ∑ j ∈ Finset.range m, w D (j+1)

def Z (s : State) : ℚ := weightSum s.D (s.r-1)

theorem w_pos (D : Nat → Nat) (i : Nat) : 0 < w D i :=
  pow_pos (by norm_num) _

theorem prefix_zero (D : Nat → Nat) : weightSum D 0 = 0 := by simp [weightSum]

theorem prefix_succ (D : Nat → Nat) (m : Nat) :
    weightSum D (m+1) = weightSum D m + w D (m+1) := by
  simp only [weightSum, Finset.sum_range_succ]

theorem prefix_nonneg (D : Nat → Nat) (m : Nat) : 0 ≤ weightSum D m :=
  Finset.sum_nonneg fun j _ => (w_pos D (j+1)).le

theorem prefix_pos (D : Nat → Nat) {m : Nat} (hm : 0 < m) : 0 < weightSum D m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [prefix_succ]
  linarith [prefix_nonneg D m,w_pos D (m+1)]

theorem w_antitone_pow {a b : Nat} (h : a ≤ b) :
    (1/2:ℚ)^b ≤ (1/2:ℚ)^a := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [pow_succ]
    have hn : 0 ≤ (1/2:ℚ)^b := pow_nonneg (by norm_num) _
    linarith

theorem Z_pos {s : State} (h : 1 < s.r) : 0 < Z s :=
  prefix_pos s.D (by omega)

theorem exists_cut (s : State) : ∃ c, 2*Z s ≤ 3*weightSum s.D c := by
  refine ⟨s.r-1, ?_⟩
  have h := prefix_nonneg s.D (s.r-1)
  unfold Z
  linarith

noncomputable def cut (s : State) : Nat := Nat.find (exists_cut s)

theorem cut_le (s : State) : cut s ≤ s.r-1 := by
  apply Nat.find_min'
  unfold Z
  linarith [prefix_nonneg s.D (s.r-1)]

theorem cut_ge {s : State} (h : 1 < s.r) : 0 < cut s := by
  have hc := Nat.find_spec (exists_cut s)
  change 2*Z s ≤ 3*weightSum s.D (cut s) at hc
  by_contra! hz
  have he : cut s = 0 := by omega
  rw [he,prefix_zero] at hc
  linarith [Z_pos h]

theorem cut_spec (s : State) : 2*Z s ≤ 3*weightSum s.D (cut s) :=
  Nat.find_spec (exists_cut s)

theorem cut_min {s : State} {j : Nat} (h : j < cut s) :
    3*weightSum s.D j < 2*Z s :=
  lt_of_not_ge (Nat.find_min (exists_cut s) h)

def left (s : State) : State := ⟨cut s,s.D⟩

def advance (D : Nat → Nat) (c i : Nat) : Nat :=
  if i ≤ c then D i + 1 else D i

def right (s : State) : State := ⟨s.r,advance s.D (cut s)⟩

theorem advance_antitone {D : Nat → Nat} (h : Antitone D) (c : Nat) :
    Antitone (advance D c) := by
  intro i j hij
  have hd := h hij
  unfold advance
  split <;> split <;> omega

theorem left_valid {k : Nat} {s : State} (hs : Valid s) (hl : live k s) :
    Valid (left s) := ⟨cut_ge hl.1,hs.2⟩

theorem right_valid {s : State} (hs : Valid s) : Valid (right s) :=
  ⟨hs.1,advance_antitone hs.2 _⟩

theorem w_advance_le (D : Nat → Nat) (c i : Nat) (h : i ≤ c) :
    w (advance D c) i = w D i / 2 := by
  simp [w,advance,h,pow_succ,div_eq_mul_inv]

theorem w_advance_gt (D : Nat → Nat) (c i : Nat) (h : c < i) :
    w (advance D c) i = w D i := by simp [w,advance,not_le.mpr h]

theorem prefix_advance (D : Nat → Nat) (c m : Nat) :
    weightSum (advance D c) m = weightSum D m - weightSum D (min c m)/2 := by
  induction m with
  | zero => simp [prefix_zero]
  | succ m ih =>
    rw [prefix_succ,prefix_succ,ih]
    by_cases hc : m+1 ≤ c
    · rw [Nat.min_eq_right (by omega : m ≤ c),Nat.min_eq_right hc,
        prefix_succ,w_advance_le _ _ _ hc]
      ring
    · have hm : c ≤ m := by omega
      rw [Nat.min_eq_left hm,Nat.min_eq_left (by omega : c ≤ m+1),
        w_advance_gt _ _ _ (by omega : c < m+1)]
      ring

theorem left_shrink {s : State} (h : 1 < s.r) : Z (left s) < (2/3)*Z s := by
  have hlt : cut s-1 < cut s := by have := cut_ge h; omega
  have hc := cut_min hlt
  change weightSum s.D (cut s-1) < (2/3)*Z s
  linarith

theorem right_shrink (s : State) : Z (right s) ≤ (2/3)*Z s := by
  change weightSum (advance s.D (cut s)) (s.r-1) ≤ (2/3)*Z s
  rw [prefix_advance,Nat.min_eq_left (cut_le s)]
  have hc := cut_spec s
  change weightSum s.D (s.r-1) - weightSum s.D (cut s)/2 ≤ (2/3)*Z s
  unfold Z at *
  linarith

theorem lemma9_shrink {k : Nat} {s : State} (h : live k s) :
    1 ≤ cut s ∧ cut s < s.r ∧
      Z (left s) < (2/3)*Z s ∧ Z (right s) ≤ (2/3)*Z s := by
  have hp := cut_ge h.1
  have he := cut_le s
  exact ⟨by omega,by have := h.1; omega,left_shrink h.1,right_shrink s⟩

def root (k : Nat) : State := ⟨2^k,fun _ => 0⟩

theorem root_valid (k : Nat) : Valid (root k) :=
  ⟨Nat.pow_pos (by decide),fun _ _ _ => le_rfl⟩

theorem root_Z (k : Nat) : Z (root k) < (2:ℚ)^k := by
  have hpos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have he : Z (root k) = (((2:Nat)^k-1 : Nat):ℚ) := by
    simp [Z,root,weightSum,w]
  rw [he, Nat.cast_sub (by omega : 1 ≤ (2:Nat)^k)]
  push_cast
  linarith

theorem live_Z_lower {k : Nat} {s : State} (h : live k s) :
    (1/2:ℚ)^k ≤ Z s := by
  have hr : s.r-1-1+1 = s.r-1 := by have := h.1; omega
  have he := prefix_succ s.D (s.r-1-1)
  rw [hr] at he
  unfold Z
  rw [he]
  have hw := w_antitone_pow (show s.D (s.r-1) ≤ k from h.2.le)
  have hn := prefix_nonneg s.D (s.r-1-1)
  unfold w
  linarith

def limit (k q : Nat) : ℚ := (2:ℚ)^k * (2/3)^q

theorem limit_succ (k q : Nat) : limit k (q+1) = (2/3)*limit k q := by
  simp [limit,pow_succ,mul_assoc,mul_left_comm,mul_comm]

theorem root_limit (k : Nat) : Z (root k) < limit k 0 := by
  simpa [limit] using root_Z k

theorem branch_limits {k q : Nat} {s : State} (hl : live k s)
    (hz : Z s < limit k q) :
    Z (left s) < limit k (q+1) ∧ Z (right s) < limit k (q+1) := by
  rw [limit_succ]
  constructor
  · linarith [left_shrink hl.1]
  · linarith [right_shrink s]

theorem limit_final (k : Nat) : limit k (4*k) ≤ (1/2:ℚ)^k := by
  unfold limit
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem lemma9_stop {k : Nat} {s : State} (hv : Valid s)
    (hz : Z s < limit k (4*k)) : stopped k s := by
  by_contra! h
  have hl := not_stopped_live hv h
  exact (not_lt_of_ge (live_Z_lower hl)) (hz.trans_le (limit_final k))

end
end Reach285.Schedule
end

section

namespace Reach285

def Fits (α : Type) [Fintype α] (k : Nat) : Prop := Fintype.card α ≤ 2 ^ k

theorem Fits.pair {α β : Type} [Fintype α] [Fintype β] {j k : Nat}
    (h : Fits α j) (g : Fits β k) : Fits (α × β) (j + k) := by
  unfold Fits
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul h g

theorem Fits.array {α : Type} [Fintype α] {k : Nat} (n : Nat) (h : Fits α k) :
    Fits (Fin n → α) (k * n) := by
  unfold Fits
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left h n

end Reach285
end

section

namespace Reach285.OutputGap

variable {X X₀ X₁ R Y : Type*}

noncomputable def tv [Fintype Y] (f g : Y → ℝ) : ℝ := (∑ y, |f y - g y|) / 2

noncomputable def law [Fintype X] [Fintype R] [DecidableEq Y]
    (μ : X → ℝ) (play : X → R → Y) (y : Y) : ℝ :=
  ∑ x, μ x * (((Finset.univ.filter fun r => play x r = y).card : ℝ) / Fintype.card R)

section Law
variable [Fintype X] [Fintype R] [DecidableEq Y]

theorem law_event (μ : X → ℝ) (play : X → R → Y) (s : Finset Y) :
    ∑ y ∈ s, law μ play y =
      ∑ x, μ x * (((Finset.univ.filter fun r => play x r ∈ s).card : ℝ) / Fintype.card R) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ s (play x)]

theorem sum_law [Fintype Y] [Nonempty R] (μ : X → ℝ) (play : X → R → Y)
    (hs : ∑ x, μ x = 1) : ∑ y, law μ play y = 1 := by
  have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := R)).ne'
  rw [law_event]
  simpa [div_self hr] using hs

theorem answer_mass_gt [Fintype Y] (μ : X → ℝ) (play : X → R → Y)
    (answer : Y → Bool) (b : Bool) (a : ℝ)
    (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (h : ∀ x, a < ((Finset.univ.filter fun r => answer (play x r) = b).card : ℝ) /
      Fintype.card R) :
    a < ∑ y ∈ Finset.univ.filter (fun y => answer y = b), law μ play y := by
  have hp : ∃ x, 0 < μ x := by
    by_contra! hneg
    have hz : ∑ x, μ x ≤ 0 := Finset.sum_nonpos (fun x _ => hneg x)
    linarith
  obtain ⟨x, hx⟩ := hp
  rw [law_event]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    a = ∑ i, μ i * a := by rw [← Finset.sum_mul, hs, one_mul]
    _ < _ := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hn i))
      ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left (h x) hx⟩

end Law

theorem correct_sum_le [Fintype Y] (f g : Y → ℝ) (answer : Y → Bool)
    (hf : ∑ y, f y = 1) (hg : ∑ y, g y = 1) :
    (∑ y ∈ Finset.univ.filter (fun y => answer y = false), f y) +
    (∑ y ∈ Finset.univ.filter (fun y => answer y = true), g y) ≤ 1 + tv f g := by
  have h (y : Y) :
      2 * (if answer y = false then f y else 0) +
      2 * (if answer y = true then g y else 0) ≤ f y + g y + |f y - g y| := by
    cases answer y <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [le_abs_self (f y - g y), neg_le_abs (f y - g y)]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun y _ => h y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hf, hg] at hu
  unfold tv
  linarith

theorem tv_gt_sixth [Fintype X₀] [Fintype X₁] [Fintype R] [Nonempty R]
    [Fintype Y] [DecidableEq Y] (μ₀ : X₀ → ℝ) (μ₁ : X₁ → ℝ)
    (play₀ : X₀ → R → Y) (play₁ : X₁ → R → Y) (answer : Y → Bool)
    (hn₀ : ∀ x, 0 ≤ μ₀ x) (hn₁ : ∀ x, 0 ≤ μ₁ x)
    (hs₀ : ∑ x, μ₀ x = 1) (hs₁ : ∑ x, μ₁ x = 1)
    (h₀ : ∀ x, (7:ℝ)/12 < ((Finset.univ.filter fun r => answer (play₀ x r) = false).card : ℝ) /
      Fintype.card R)
    (h₁ : ∀ x, (7:ℝ)/12 < ((Finset.univ.filter fun r => answer (play₁ x r) = true).card : ℝ) /
      Fintype.card R) :
    (1:ℝ)/6 < tv (law μ₀ play₀) (law μ₁ play₁) := by
  have p₀ := answer_mass_gt μ₀ play₀ answer false _ hn₀ hs₀ h₀
  have p₁ := answer_mass_gt μ₁ play₁ answer true _ hn₁ hs₁ h₁
  have h := correct_sum_le _ _ answer (sum_law μ₀ play₀ hs₀) (sum_law μ₁ play₁ hs₁)
  linarith

end Reach285.OutputGap
end

section

namespace Reach285
noncomputable section

variable {Y : Type} [Fintype Y]

def klBits (p q : Y → ℝ) : ℝ :=
  (∑ y, p y * Real.log (p y / q y)) / Real.log 2

theorem kl_tangent {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) (hb : 0 < b) :
    p * Real.log b + p - q * b ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simpa using (mul_nonneg hq hb.le)
  have hq' := hs hp'
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hq' hb) hp')) hp
  rw [Real.log_div (mul_pos hq' hb).ne' hp'.ne', Real.log_mul hq'.ne' hb.ne',
    mul_sub p (q * b / p), mul_div_cancel₀ _ hp'.ne'] at h
  rw [Real.log_div hp'.ne' hq'.ne']
  linarith

theorem klBits_nonneg (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) (hs : ∀ y, 0 < p y → 0 < q y) :
    0 ≤ klBits p q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    kl_tangent (hp y) (hq y) (hs y) (show (0:ℝ) < 1 by norm_num)
  simp only [Real.log_one, mul_zero, zero_add, mul_one, Finset.sum_sub_distrib,
    hp1, hq1, sub_self] at h
  exact div_nonneg h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem hellinger_term_le_kl {p q : ℝ} (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p - Real.sqrt (p * q) ≤ p * Real.log (p / q) / 2 := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simp
  have hq := hs hp'
  have hm : p * Real.sqrt (q / p) = Real.sqrt (p * q) := by
    calc
      _ = Real.sqrt (p * p) * Real.sqrt (q / p) := by rw [Real.sqrt_mul_self hp]
      _ = _ := by rw [← Real.sqrt_mul (mul_nonneg hp hp), mul_assoc, mul_div_cancel₀ _ hp'.ne']
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hq hp'))) hp
  rw [Real.log_sqrt (div_nonneg hq0 hp), Real.log_div hq.ne' hp'.ne', mul_sub p (Real.sqrt _),
    hm] at h
  rw [Real.log_div hp'.ne' hq.ne']
  linarith

theorem hellingerSq_le_kl (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hs : ∀ y, 0 < p y → 0 < q y) :
    1 - ∑ y, Real.sqrt (p y * q y) ≤ Real.log 2 * klBits p q / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ => hellinger_term_le_kl (hp y) (hq y) (hs y)
  rw [Finset.sum_sub_distrib, hp1, ← Finset.sum_div] at h
  rw [klBits, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  exact h

end
end Reach285
end

section

namespace Reach285
noncomputable section

variable {X Y : Type}

theorem log_sum_ineq (s : Finset Y) (p q : Y → ℝ)
    (hp : ∀ y ∈ s, 0 ≤ p y) (hq : ∀ y ∈ s, 0 ≤ q y)
    (hs : ∀ y ∈ s, 0 < p y → 0 < q y) :
    (∑ y ∈ s, p y) * Real.log ((∑ y ∈ s, p y) / (∑ y ∈ s, q y)) ≤
      ∑ y ∈ s, p y * Real.log (p y / q y) := by
  rcases (Finset.sum_nonneg hp).eq_or_lt with hzero | hpos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hzero.symm
    rw [← hzero, zero_mul]
    exact Finset.sum_nonneg fun y hy => by simp [hz y hy]
  obtain ⟨y, hy, hpy⟩ := (Finset.sum_pos_iff_of_nonneg hp).mp hpos
  have hqpos := (Finset.sum_pos_iff_of_nonneg hq).mpr ⟨y, hy, hs y hy hpy⟩
  have h := Finset.sum_le_sum (s := s) fun i hi =>
    kl_tangent (hp i hi) (hq i hi) (hs i hi) (div_pos hpos hqpos)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    mul_div_cancel₀ _ hqpos.ne', add_sub_cancel_right] at h
  exact h

variable [Fintype Y]

def entropyBits (p : Y → ℝ) : ℝ :=
  -(∑ y, p y * Real.log (p y)) / Real.log 2

theorem entropyBits_nonneg (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    0 ≤ entropyBits p := by
  apply div_nonneg _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro y _
  have hy : p y ≤ 1 :=
    (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ y)).trans_eq hp1
  exact mul_nonpos_of_nonneg_of_nonpos (hp y) (Real.log_nonpos (hp y) hy)

theorem entropyBits_le_log_card (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    entropyBits p ≤ Real.log (Fintype.card Y) / Real.log 2 := by
  have h := log_sum_ineq Finset.univ p (fun _ => 1) (fun y _ => hp y)
    (fun _ _ => zero_le_one) (fun _ _ _ => zero_lt_one)
  simp only [hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div,
    Real.log_inv, one_mul, div_one] at h
  exact div_le_div_of_nonneg_right (neg_le.mp h) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

variable [Fintype X]

def mixture (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, μ x * K x y

def infoBits (μ : X → ℝ) (K : X → Y → ℝ) : ℝ :=
  ∑ x, μ x * klBits (K x) (mixture μ K)

omit [Fintype Y] in
theorem mixture_nonneg (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) (y : Y) :
    0 ≤ mixture μ K y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hK x y)

theorem mixture_sum (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ1 : ∑ x, μ x = 1) (hK1 : ∀ x, ∑ y, K x y = 1) :
    ∑ y, mixture μ K y = 1 := by
  unfold mixture
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK1, mul_one, hμ1]

omit [Fintype Y] in
theorem mixture_pos (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) {x : X} {y : Y}
    (hx : 0 < μ x) (hy : 0 < K x y) : 0 < mixture μ K y :=
  (Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hμ i) (hK i y))).mpr
    ⟨x, Finset.mem_univ x, mul_pos hx hy⟩

theorem infoBits_nonneg (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1) :
    0 ≤ infoBits μ K := by
  apply Finset.sum_nonneg
  intro x _
  rcases (hμ x).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonneg h.le (klBits_nonneg _ _ (hK x) (mixture_nonneg μ K hμ hK)
    (hK1 x) (mixture_sum μ K hμ1 hK1) (fun _ => mixture_pos μ K hμ hK h))

theorem infoBits_eq_entropy_sub (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    infoBits μ K = entropyBits (mixture μ K) - ∑ x, μ x * entropyBits (K x) := by
  have he (x : X) (y : Y) :
      μ x * (K x y * Real.log (K x y / mixture μ K y)) =
        μ x * (K x y * Real.log (K x y)) - μ x * K x y * Real.log (mixture μ K y) := by
    rcases (hμ x).eq_or_lt with hx | hx
    · simp [← hx]
    rcases (hK x y).eq_or_lt with hy | hy
    · simp [← hy]
    rw [Real.log_div hy.ne' (mixture_pos μ K hμ hK hx hy).ne']
    ring
  have hm : ∑ x, ∑ y, μ x * K x y * Real.log (mixture μ K y) =
      ∑ y, mixture μ K y * Real.log (mixture μ K y) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, mixture]
  simp only [infoBits, klBits, entropyBits, ← mul_div_assoc, ← Finset.sum_div,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, he, Finset.sum_sub_distrib, hm]
  ring

theorem infoBits_le_log_card (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1) :
    infoBits μ K ≤ Real.log (Fintype.card Y) / Real.log 2 := by
  rw [infoBits_eq_entropy_sub μ K hμ hK]
  exact (sub_le_self _ (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hμ x) (entropyBits_nonneg _ (hK x) (hK1 x)))).trans
    (entropyBits_le_log_card _ (mixture_nonneg μ K hμ hK) (mixture_sum μ K hμ1 hK1))

theorem infoBits_le_width (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1)
    {w : Nat} (hcard : Fintype.card Y ≤ 2^w) : infoBits μ K ≤ (w : ℝ) := by
  refine (infoBits_le_log_card μ K hμ hμ1 hK hK1).trans ?_
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with hz | hp
  · rw [hz, Nat.cast_zero, Real.log_zero, Real.log_pow]
    exact mul_nonneg (by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hcard)

end
end Reach285
end

section

namespace Reach285
noncomputable section
variable {Θ X Y : Type} [Fintype Θ] [Fintype X] [Fintype Y]

def condInfoBits (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ) : ℝ :=
  ∑ t, ν t * infoBits (μ t) (K t)

theorem condInfoBits_le_width (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    (hμ : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
    (hK : ∀ t x y, 0 ≤ K t x y) (hK1 : ∀ t x, ∑ y, K t x y = 1)
    {w : Nat} (hcard : Fintype.card Y ≤ 2^w) : condInfoBits ν μ K ≤ (w : ℝ) := by
  calc
    _ ≤ ∑ t, ν t * (w : ℝ) := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (infoBits_le_width _ _ (hμ t) (hμ1 t) (hK t) (hK1 t) hcard) (hν t)
    _ = _ := by rw [← Finset.sum_mul, hν1, one_mul]

omit [Fintype Y] in
theorem mixture_joint (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ) :
    mixture (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2) =
      mixture ν (fun t => mixture (μ t) (K t)) := by
  funext y
  simp only [mixture, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem infoBits_chain (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hμ : ∀ t x, 0 ≤ μ t x) (hK : ∀ t x y, 0 ≤ K t x y) :
    infoBits (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2) =
      infoBits ν (fun t => mixture (μ t) (K t)) + condInfoBits ν μ K := by
  rw [infoBits_eq_entropy_sub (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2)
        (fun a => mul_nonneg (hν a.1) (hμ a.1 a.2))
        (fun a => hK a.1 a.2), mixture_joint,
      infoBits_eq_entropy_sub ν _ hν (fun t => mixture_nonneg _ _ (hμ t) (hK t))]
  simp only [condInfoBits, fun t => infoBits_eq_entropy_sub _ _ (hμ t) (hK t),
    Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem condInfoBits_le_joint (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    (hμ : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
    (hK : ∀ t x y, 0 ≤ K t x y) (hK1 : ∀ t x, ∑ y, K t x y = 1) :
    condInfoBits ν μ K ≤
      infoBits (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2) := by
  rw [infoBits_chain ν μ K hν hμ hK]
  exact le_add_of_nonneg_left (infoBits_nonneg _ _ hν hν1
    (fun t => mixture_nonneg _ _ (hμ t) (hK t))
    (fun t => mixture_sum _ _ (hμ1 t) (hK1 t)))

omit [Fintype Y] in
theorem mixture_swap (ν : Θ → ℝ) (μ : X → ℝ) (K : Θ → X → Y → ℝ) :
    mixture μ (fun x => mixture ν (fun t => K t x)) =
      mixture ν (fun t => mixture μ (K t)) := by
  funext y
  simp only [mixture, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

end
end Reach285
end

section

namespace Reach285
open AtlasA

variable {n : Nat}

def arcRow (g : Graph n) (i : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun j => if g i j then some (i,j) else none

theorem mem_arcRow {g : Graph n} {i u v : Fin n} :
    (u,v) ∈ arcRow g i ↔ i = u ∧ g i v = true := by
  rw [arcRow, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, hj⟩
    split at hj
    · rename_i h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨rfl, h⟩
    · contradiction
  · rintro ⟨rfl, h⟩
    exact ⟨v, List.mem_finRange v, if_pos h⟩

theorem mem_arcList {g : Graph n} {u v : Fin n} :
    (u,v) ∈ arcList g ↔ g u v = true := by
  change (u,v) ∈ (List.finRange n).flatMap (arcRow g) ↔ _
  simp [List.mem_finRange, mem_arcRow]

theorem nodup_arcRow (g : Graph n) (i : Fin n) : (arcRow g i).Nodup := by
  unfold arcRow
  refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
  intro j k e hj hk
  by_cases h₁ : g i j = true
  · by_cases h₂ : g i k = true
    · simp only [h₁, h₂, if_true, Option.mem_def, Option.some.injEq] at hj hk
      exact congrArg Prod.snd (hj.trans hk.symm)
    · simp [h₂] at hk
  · simp [h₁] at hj

theorem nodup_arcList (g : Graph n) : (arcList g).Nodup := by
  change ((List.finRange n).flatMap (arcRow g)).Nodup
  refine List.nodup_flatMap.mpr ⟨fun i _ => nodup_arcRow g i, ?_⟩
  refine (List.nodup_finRange n).imp ?_
  rintro i j hne ⟨u,v⟩ hi hj
  exact hne ((mem_arcRow.mp hi).1.trans (mem_arcRow.mp hj).1.symm)

theorem arcList_split_iff {g : Graph n} {a b : List (Fin n × Fin n)} :
    (a ++ b).Perm (arcList g) ↔
      a.Nodup ∧ b.Nodup ∧ a.Disjoint b ∧
      ∀ u v, g u v = true ↔ (u,v) ∈ a ∨ (u,v) ∈ b := by
  constructor
  · intro h
    obtain ⟨ha,hb,hd⟩ := List.nodup_append'.mp (h.nodup_iff.mpr (nodup_arcList g))
    refine ⟨ha,hb,hd,?_⟩
    intro u v
    rw [← mem_arcList, ← h.mem_iff, List.mem_append]
  · rintro ⟨ha,hb,hd,h⟩
    apply (List.perm_ext_iff_of_nodup (ha.append hb hd) (nodup_arcList g)).mpr
    rintro ⟨u,v⟩
    rw [List.mem_append, mem_arcList, h]

theorem arcList_split {g : Graph n} {a b : List (Fin n × Fin n)}
    (ha : a.Nodup) (hb : b.Nodup) (hd : a.Disjoint b)
    (h : ∀ u v, g u v = true ↔ (u,v) ∈ a ∨ (u,v) ∈ b) :
    (a ++ b).Perm (arcList g) :=
  arcList_split_iff.mpr ⟨ha,hb,hd,h⟩

end Reach285
end

section

namespace Reach285
open AtlasA
noncomputable section
variable {n : Nat}

structure Samples (s t : Fin n) (z : Bool) where
  X : Type
  [finiteX : Fintype X]
  μ : X → ℝ
  nonneg : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1
  left : X → List (Fin n × Fin n)
  right : X → List (Fin n × Fin n)
  graph : X → Graph n
  simple : ∀ i v, graph i v v = false
  order : ∀ i, (left i ++ right i).Perm (arcList (graph i))
  correct : ∀ i, reachable (graph i) s t ↔ z = true

end
end Reach285
end

section

namespace Reach285.Reweight
noncomputable section
open Reach285.OutputGap

abbrev Site (d : Nat) := Fin d × Fin d

variable {Ω : Type*} [Fintype Ω] {d : Nat}

def mean (μ f : Ω → ℝ) : ℝ := ∑ w, μ w * f w

theorem mean_sum {I : Type*} [Fintype I] (μ : Ω → ℝ) (f : I → Ω → ℝ) :
    mean μ (fun w => ∑ i, f i w) = ∑ i, mean μ (f i) := by
  unfold mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_scale (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    mean μ (fun w => c * f w) = c * mean μ f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def joint (x y : Site d) : ℝ :=
  if x = y then 1 / 32
  else if x.1 = y.1 ∨ x.2 = y.2 then 4 / 1024 else 1 / 1024

structure Moments (μ : Ω → ℝ) (E : Site d → Ω → ℝ) : Prop where
  first : ∀ x, mean μ (E x) = 1 / 32
  second : ∀ x y, mean μ (fun w => E x w * E y w) = joint x y

theorem joint_expand (x y : Site d) :
    joint x y = 1/1024 + (if x.1 = y.1 then 3/1024 else 0) +
      (if x.2 = y.2 then 3/1024 else 0) + (if x = y then 25/1024 else 0) := by
  by_cases h : x.1 = y.1 <;> by_cases k : x.2 = y.2 <;>
    norm_num [joint, Prod.ext_iff, h, k]

theorem joint_sum (x : Site d) :
    ∑ y, joint x y = ((d:ℝ)^2 + 6*d + 25) / 1024 := by
  simp only [joint_expand, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  have hr : (∑ y : Site d, if x.1 = y.1 then (3:ℝ)/1024 else 0) = d*(3:ℝ)/1024 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
    ring
  have hc : (∑ y : Site d, if x.2 = y.2 then (3:ℝ)/1024 else 0) = d*(3:ℝ)/1024 := by
    rw [Fintype.sum_prod_type]
    simp
    ring
  rw [hr, hc]
  simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

def weight (E : Site d → Ω → ℝ) (w : Ω) : ℝ :=
  32 / (d:ℝ)^2 * (∑ x, E x w)

def weighted (μ : Ω → ℝ) (E : Site d → Ω → ℝ) (w : Ω) : ℝ := μ w * weight E w

variable {μ : Ω → ℝ} {E : Site d → Ω → ℝ}

omit [Fintype Ω] in

theorem weighted_eq_mixture (μ : Ω → ℝ) (E : Site d → Ω → ℝ) (w : Ω) :
    weighted μ E w = (∑ x, μ w * (32 * E x w)) / (d:ℝ)^2 := by
  rw [weighted, weight, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem mean_weight (hd : 0 < d) (h : Moments μ E) :
    mean μ (weight E) = 1 := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  unfold weight
  rw [mean_scale, mean_sum]
  simp only [h.first, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem second_weight (hd : 0 < d) (h : Moments μ E) :
    mean μ (fun w => (weight E w)^2) = ((d:ℝ)^2 + 6*d + 25)/(d:ℝ)^2 := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  have hex (w : Ω) : (weight E w)^2 =
      (32 / (d:ℝ)^2)^2 * ∑ x, ∑ y, E x w * E y w := by
    rw [weight, mul_pow, pow_two (∑ x, E x w), Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hex]
  rw [mean_scale]
  simp only [mean_sum, h.second, joint_sum]
  simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

theorem variance_weight (hd : 0 < d) (hm : ∑ w, μ w = 1) (h : Moments μ E) :
    mean μ (fun w => (weight E w - 1)^2) = (6*(d:ℝ)+25)/(d:ℝ)^2 := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  calc
    _ = mean μ (fun w => (weight E w)^2) - 2 * mean μ (weight E) + ∑ w, μ w := by
      unfold mean
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [second_weight hd h, mean_weight hd h, hm]
      field_simp
      ring

theorem mean_abs_le (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1) (f : Ω → ℝ) :
    mean μ (fun w => |f w|) ≤ Real.sqrt (mean μ (fun w => (f w)^2)) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w => Real.sqrt (μ w)) (fun w => Real.sqrt (μ w) * |f w|)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (hn _), mul_pow, sq_abs, hm, one_mul] at hc
  exact Real.le_sqrt_of_sq_le hc

theorem tv_weighted_eq (hn : ∀ w, 0 ≤ μ w) (E : Site d → Ω → ℝ) :
    tv (weighted μ E) μ = mean μ (fun w => |weight E w - 1|) / 2 := by
  unfold tv mean
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [weighted, show μ w * weight E w - μ w = μ w * (weight E w - 1) by ring,
    abs_mul, abs_of_nonneg (hn w)]

theorem tv_weighted (hd : 0 < d) (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (h : Moments μ E) :
    tv (weighted μ E) μ ≤ Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2 := by
  rw [tv_weighted_eq hn, ← variance_weight hd hm h]
  exact div_le_div_of_nonneg_right (mean_abs_le hn hm _) (by norm_num)

end
end Reach285.Reweight
end

section

namespace Reach285.Reweight
noncomputable section

section Fair
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fair (ι : Type*) [Fintype ι] (_ : ι → Bool) : ℝ := ∏ _ : ι, (1:ℝ)/2

omit [DecidableEq ι] in
theorem fair_nonneg (w : ι → Bool) : 0 ≤ fair ι w :=
  Finset.prod_nonneg fun _ _ => by norm_num

theorem fair_mean_prod (f : ι → Bool → ℝ) :
    mean (fair ι) (fun w => ∏ i, f i (w i)) = ∏ i, (f i true + f i false)/2 := by
  simp only [mean, fair, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => (1:ℝ)/2 * f i b)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  ring

theorem fair_mass (ι : Type*) [Fintype ι] [DecidableEq ι] : ∑ w, fair ι w = 1 := by
  have h := fair_mean_prod (fun (_ : ι) (_ : Bool) => (1:ℝ))
  norm_num [mean] at h
  exact h

def marked (s : Finset ι) (w : ι → Bool) : ℝ :=
  ∏ i, if i ∈ s then (if w i then 1 else 0) else 1

theorem marked_is_indicator (s : Finset ι) (w : ι → Bool) :
    marked s w = if ∀ i ∈ s, w i = true then 1 else 0 := by
  split
  · rename_i h
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ s
    · simp [hi, h i hi]
    · simp [hi]
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hw⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hw])

theorem marked_union (s t : Finset ι) (w : ι → Bool) :
    marked s w * marked t w = marked (s ∪ t) w := by
  unfold marked
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> cases w i <;> simp [hi,hj]

theorem mean_marked (s : Finset ι) :
    mean (fair ι) (marked s) = ((1:ℝ)/2)^s.card := by
  unfold marked
  rw [fair_mean_prod (fun i b => if i ∈ s then (if b then 1 else 0) else 1)]
  calc
    _ = ∏ i, if i ∈ s then (1:ℝ)/2 else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> norm_num [hi]
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end Fair

variable {d : Nat}

abbrev Coord (d : Nat) := (Fin d × Bool) ⊕ (Fin d × Bool) ⊕ Site d

def needed (x : Site d) : Finset (Coord d) :=
  {.inl (x.1,false), .inl (x.1,true), .inr (.inl (x.2,false)), .inr (.inl (x.2,true)),
    .inr (.inr x)}

theorem needed_card (x : Site d) : (needed x).card = 5 := by
  simp [needed, Finset.card_insert_of_notMem]

theorem needed_union_card (x y : Site d) :
    (needed x ∪ needed y).card =
      if x = y then 5 else if x.1 = y.1 ∨ x.2 = y.2 then 8 else 10 := by
  by_cases h : x.1 = y.1
  · by_cases k : x.2 = y.2
    · rw [Prod.ext h k, Finset.union_idempotent, needed_card, if_pos rfl]
    · simp [needed, Finset.insert_union, Finset.singleton_union, Finset.card_insert_of_notMem,
        Prod.ext_iff, h, k, Ne.symm k]
  · by_cases k : x.2 = y.2
    · simp [needed, Finset.insert_union, Finset.singleton_union, Finset.card_insert_of_notMem,
        Prod.ext_iff, h, k, Ne.symm h]
    · simp [needed, Finset.insert_union, Finset.singleton_union, Finset.card_insert_of_notMem,
        Prod.ext_iff, h, k, Ne.symm h, Ne.symm k]

theorem moments_of_fair {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (bits : Ω → Coord d → Bool)
    (h : ∀ s, mean μ (fun w => marked s (bits w)) = ((1:ℝ)/2)^s.card) :
    Moments μ (fun x w => marked (needed x) (bits w)) := by
  constructor
  · intro x
    rw [h, needed_card]
    norm_num
  · intro x y
    simp only [marked_union]
    rw [h, needed_union_card, joint]
    split_ifs <;> norm_num

theorem fair_moments (d : Nat) :
    Moments (fair (Coord d)) (fun x => marked (needed (d := d) x)) :=
  moments_of_fair (fun w => w) (fun s => mean_marked s)

def inactive (h : Site (d+1)) (x : Site d) : Site (d+1) :=
  (h.1.succAbove x.1, h.2.succAbove x.2)

theorem inactive_ne (h : Site (d+1)) (x : Site d) :
    (inactive h x).1 ≠ h.1 ∧ (inactive h x).2 ≠ h.2 :=
  ⟨Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩

def pairBits {G : Nat} (active : Fin G) (coins : Fin G × Bool → Bool) (i : Fin G) :
    Bool × Bool :=
  if i = active then (true, true)
  else if coins (i,false) then (coins (i,true), false) else (false, coins (i,true))

def matrixBit {G : Nat} (h : Site G) (z : Bool) (w : Coord G → Bool) (y : Site G) : Bool :=
  if y = h then z else !(w (.inr (.inr y)))

def inactiveEvent (h : Site (d+1)) (x : Site d) : (Coord (d+1) → Bool) → ℝ :=
  marked (needed (inactive h x))

theorem inactive_moments (h : Site (d+1)) :
    Moments (fair (Coord (d+1))) (inactiveEvent h) := by
  have hm := fair_moments (d+1)
  refine ⟨fun x => hm.first (inactive h x), ?_⟩
  intro x y
  have he : joint (inactive h x) (inactive h y) = joint x y := by
    simp only [joint, inactive, Prod.ext_iff, Fin.succAbove_right_inj]
  exact (hm.second (inactive h x) (inactive h y)).trans he

theorem inactive_reweight (hd : 0 < d) (h : Site (d+1)) :
    let μ := fair (Coord (d+1))
    let E := inactiveEvent h
    mean μ (weight E) = 1 ∧
    mean μ (fun w => (weight E w - 1)^2) = (6*(d:ℝ)+25)/(d:ℝ)^2 ∧
    OutputGap.tv (weighted μ E) μ ≤ Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2 :=
  ⟨mean_weight hd (inactive_moments h), variance_weight hd (fair_mass _) (inactive_moments h),
    tv_weighted hd fair_nonneg (fair_mass _) (inactive_moments h)⟩

end
end Reach285.Reweight
end

section

namespace Reach285
noncomputable section
namespace OutputGap

variable {X Y Z R : Type*} [Fintype X] [Fintype Y] [Fintype R]
  [DecidableEq Z]

def push (f : Y → Z) (p : Y → ℝ) (z : Z) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => f y = z), p y

theorem tv_push [Fintype Z] (f : Y → Z) (p q : Y → ℝ) :
    tv (push f p) (push f q) ≤ tv p q := by
  unfold tv push
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ z, ∑ y ∈ Finset.univ.filter (fun y => f y = z), |p y - q y| := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise Finset.univ f (fun y => |p y - q y|)

theorem tv_joint (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (p q : X → Y → ℝ) :
    tv (fun u : X × Y => μ u.1 * p u.1 u.2) (fun u => μ u.1 * q u.1 u.2) =
      ∑ x, μ x * tv (p x) (q x) := by
  unfold tv
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [← mul_sub, abs_mul, abs_of_nonneg (hμ x), ← Finset.mul_sum, mul_div_assoc]

end OutputGap

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap
variable {Y : Type} [Fintype Y]

structure IsLaw (p : Y → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ p y
  mass : ∑ y, p y = 1

def hellingerSq (p q : Y → ℝ) : ℝ := 1 - ∑ y, Real.sqrt (p y * q y)

def hellinger (p q : Y → ℝ) : ℝ := Real.sqrt (hellingerSq p q)

variable {p q r : Y → ℝ}

theorem hellingerSq_comm (p q : Y → ℝ) : hellingerSq p q = hellingerSq q p := by
  unfold hellingerSq
  congr 1
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]

theorem root_diff_sq (hp : IsLaw p) (hq : IsLaw q) :
    (∑ y, (Real.sqrt (p y) - Real.sqrt (q y))^2) = 2 * hellingerSq p q := by
  have he (y : Y) : (Real.sqrt (p y) - Real.sqrt (q y))^2 =
      p y + q y - 2 * Real.sqrt (p y * q y) := by
    rw [sub_sq, Real.sq_sqrt (hp.nonneg y), Real.sq_sqrt (hq.nonneg y),
      Real.sqrt_mul (hp.nonneg y)]
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.mass, hq.mass,
    ← Finset.mul_sum, hellingerSq]
  ring

theorem hellingerSq_nonneg (hp : IsLaw p) (hq : IsLaw q) : 0 ≤ hellingerSq p q := by
  have h : 0 ≤ ∑ y, (Real.sqrt (p y) - Real.sqrt (q y))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [root_diff_sq hp hq] at h
  linarith

theorem hellinger_squared (hp : IsLaw p) (hq : IsLaw q) :
    hellinger p q ^ 2 = hellingerSq p q := Real.sq_sqrt (hellingerSq_nonneg hp hq)

theorem tv_sq_le_two_hellingerSq (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) :
    (OutputGap.tv p q)^2 ≤ 2 * (1 - ∑ y, Real.sqrt (p y * q y)) := by
  let f := fun y => |Real.sqrt (p y) - Real.sqrt (q y)|
  let g := fun y => Real.sqrt (p y) + Real.sqrt (q y)
  have hfg (y : Y) : f y * g y = |p y - q y| := by
    have hg : 0 ≤ g y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      _ = |(Real.sqrt (p y) - Real.sqrt (q y)) * g y| := by rw [abs_mul, abs_of_nonneg hg]
      _ = _ := by unfold g; rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)]
  have hgg : ∑ y, g y ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ y, (2 * p y + 2 * q y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        dsimp [g]
        nlinarith [Real.sq_sqrt (hp y), Real.sq_sqrt (hq y),
          sq_nonneg (Real.sqrt (p y) - Real.sqrt (q y))]
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]; norm_num
  have hff : ∑ y, f y ^ 2 = 2 * hellingerSq p q := by
    simp only [f, sq_abs]
    exact root_diff_sq ⟨hp,hp1⟩ ⟨hq,hq1⟩
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
    (mul_le_mul_of_nonneg_left hgg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp only [hfg, hff] at hcs
  change (tv p q)^2 ≤ 2 * hellingerSq p q
  unfold tv
  linarith

theorem hellinger_triangle (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    hellinger p r ≤ hellinger p q + hellinger q r := by
  let a := fun y => Real.sqrt (p y) - Real.sqrt (q y)
  let b := fun y => Real.sqrt (q y) - Real.sqrt (r y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha : ∑ y, a y ^ 2 = 2 * hellingerSq p q := root_diff_sq hp hq
  have hb : ∑ y, b y ^ 2 = 2 * hellingerSq q r := root_diff_sq hq hr
  have hab : ∑ y, a y * b y ≤ 2 * hellinger p q * hellinger q r := by
    rw [ha, hb, ← hellinger_squared hp hq, ← hellinger_squared hq hr] at hcs
    apply le_of_sq_le_sq _ (by unfold hellinger; positivity)
    exact hcs.trans_eq (by ring)
  have he (y : Y) : (Real.sqrt (p y) - Real.sqrt (r y))^2 =
      a y ^ 2 + b y ^ 2 + 2 * (a y * b y) := by dsimp [a,b]; ring
  have hs := root_diff_sq hp hr
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb] at hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, hellinger_squared hp hq, hellinger_squared hq hr]
  linarith

theorem hellinger_cut_paste (p₀₀ p₁₀ p₀₁ p₁₁ : Y → ℝ)
    (h : ∀ y, p₀₀ y * p₁₁ y = p₁₀ y * p₀₁ y) :
    hellinger p₀₀ p₁₁ = hellinger p₁₀ p₀₁ := by
  simp only [hellinger, hellingerSq, h]

end
end Reach285
end

section

namespace Reach285.Reweight
noncomputable section
open Reach285.OutputGap

variable {d : Nat} {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]

abbrev Draw (d : Nat) := Coord (d+1) → Bool

def original (u : A → ℝ) (s : A × Draw d) : ℝ := u s.1 * fair (Coord (d+1)) s.2

def reweighted (u : A → ℝ) (h : A → Site (d+1)) (s : A × Draw d) : ℝ :=
  u s.1 * weighted (fair _) (inactiveEvent (h s.1)) s.2

end
end Reach285.Reweight
end

section

namespace Reach285.FiveLayers
noncomputable section
open Reweight AtlasA

variable {G : Nat}

inductive Node (G : Nat)
  | src
  | l (i : Fin G)
  | u (i : Fin G)
  | v (j : Fin G)
  | r (j : Fin G)
  | dst

def tag (G : Nat) : Node G ≃ Bool ⊕ (Fin G × Bool × Bool) where
  toFun
    | .src => .inl false
    | .dst => .inl true
    | .l i => .inr (i,false,false)
    | .u i => .inr (i,false,true)
    | .v i => .inr (i,true,false)
    | .r i => .inr (i,true,true)
  invFun
    | .inl false => .src
    | .inl true => .dst
    | .inr (i,false,false) => .l i
    | .inr (i,false,true) => .u i
    | .inr (i,true,false) => .v i
    | .inr (i,true,true) => .r i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | ⟨i,b,c⟩
    · cases b <;> rfl
    · cases b <;> cases c <;> rfl

def label (G : Nat) : Node G ≃ Fin (4*G+2) :=
  (tag G).trans (Fintype.equivFinOfCardEq (by simp; omega))

structure Left (G : Nat) where
  a : Fin G → Bool
  a' : Fin G → Bool
  matrix : Site G → Bool

structure Right (G : Nat) where
  b : Fin G → Bool
  b' : Fin G → Bool

def left (h : Site G) (z : Bool) (w : Coord G → Bool) : Left G where
  a i := (pairBits h.1 (fun x => w (.inl x)) i).1
  a' j := (pairBits h.2 (fun x => w (.inr (.inl x))) j).1
  matrix := matrixBit h z w

def right (h : Site G) (w : Coord G → Bool) : Right G where
  b i := (pairBits h.1 (fun x => w (.inl x)) i).2
  b' j := (pairBits h.2 (fun x => w (.inr (.inl x))) j).2

def leftArc (a : Left G) : Node G → Node G → Bool
  | .src, .l i => a.a i
  | .u i, .v j => a.matrix (i,j)
  | .r j, .dst => a.a' j
  | _, _ => false

def rightArc (b : Right G) : Node G → Node G → Bool
  | .l i, .u k => decide (i = k) && b.b i
  | .v j, .r k => decide (j = k) && b.b' j
  | _, _ => false

theorem invariant {n : Nat} {g : Graph n} {s t : Fin n}
    (I : Fin n → Prop) (init : I s) (step : ∀ x y, I x → g x y = true → I y)
    (h : reachable g s t) : I t := by
  obtain ⟨vs,hl,hc⟩ := h
  induction vs generalizing s with
  | nil =>
    simp at hl
    exact hl ▸ init
  | cons y ys ih =>
    obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hc
    exact ih (step s y init he) (by simpa using hl) ht

theorem pair_ones (k i : Fin G) (w : Fin G × Bool → Bool) :
    (pairBits k w i).1 = true → (pairBits k w i).2 = true → i = k := by
  by_cases he : i = k
  · exact fun _ _ => he
  cases hc : w (i,false) <;> simp [pairBits,he,hc]

def visited (h : Site G) (z : Bool) (w : Coord G → Bool) : Node G → Prop
  | .src => True
  | .l i => (left h z w).a i = true
  | .u i => i = h.1
  | .v j => (left h z w).matrix (h.1,j) = true
  | .r j => (left h z w).matrix (h.1,j) = true ∧ (right h w).b' j = true
  | .dst => z = true

theorem visited_step (h : Site G) (z : Bool) (w : Coord G → Bool)
    (x y : Node G) (hi : visited h z w x)
    (he : (leftArc (left h z w) x y || rightArc (right h w) x y) = true) :
    visited h z w y := by
  cases x <;> cases y <;> simp [leftArc, rightArc, visited] at hi he ⊢
  · exact he
  · rw [← he.1]
    exact pair_ones h.1 _ (fun x => w (.inl x)) hi he.2
  · rwa [hi] at he
  · rw [← he.1]
    exact ⟨hi,he.2⟩
  · rename_i j
    have hj := pair_ones h.2 j (fun x => w (.inr (.inl x))) he hi.2
    simpa [left, matrixBit, hj] using hi.1

variable {d : Nat}

def location (d : Nat) (_ : Site (d+1)) : ℝ := 1/((d:ℝ)+1)^2

theorem location_law (d : Nat) : IsLaw (location d) := by
  constructor
  · intro i; unfold location; positivity
  · simp [location, Site]
    field_simp

end
end Reach285.FiveLayers
end

section

namespace Reach285
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def posterior (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  μ x * K x y / mixture μ K y

omit [Fintype Y] in
theorem posterior_sum (μ : X → ℝ) (K : X → Y → ℝ) {y : Y} (h : 0 < mixture μ K y) :
    ∑ x, posterior μ K y x = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self h.ne'

theorem infoBits_posterior (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    infoBits μ K = ∑ y, mixture μ K y * klBits (posterior μ K y) μ := by
  simp only [infoBits, klBits, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl ?_
  intro x _
  rcases (hμ x).eq_or_lt with hx | hx
  · simp [posterior, ← hx]
  rcases (hK x y).eq_or_lt with hy | hy
  · simp [posterior, ← hy]
  have hm := mixture_pos μ K hμ hK hx hy
  have he : posterior μ K y x / μ x = K x y / mixture μ K y := by
    rw [posterior, div_right_comm, mul_div_cancel_left₀ _ hx.ne']
  rw [he, ← mul_assoc, ← mul_assoc, posterior, mul_div_cancel₀ _ hm.ne']

namespace Independent

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def prodMass (μ : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ := ∏ i, μ i (x i)

def marg (p : (∀ i, A i) → ℝ) (i : ι) (a : A i) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x i = a), p x

omit [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem prodMass_nonneg (μ : ∀ i, A i → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (x : ∀ i, A i) :
    0 ≤ prodMass μ x := Finset.prod_nonneg fun i _ => hμ i _

omit [∀ i, DecidableEq (A i)] in
theorem prodMass_sum (μ : ∀ i, A i → ℝ) (hμ1 : ∀ i, ∑ a, μ i a = 1) :
    ∑ x, prodMass μ x = 1 := by
  unfold prodMass
  rw [← Fintype.prod_sum μ]
  simp [hμ1]

theorem marg_pos (p : (∀ i, A i) → ℝ) (hp : ∀ x, 0 ≤ p x) {x : ∀ i, A i}
    (hx : 0 < p x) (i : ι) : 0 < marg p i (x i) := by
  exact (Finset.sum_pos_iff_of_nonneg (fun z _ => hp z)).mpr
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩

theorem marg_mean (p : (∀ i, A i) → ℝ) (i : ι) (f : A i → ℝ) :
    ∑ a, marg p i a * f a = ∑ x, p x * f (x i) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x => x i) (fun x => p x * f (x i))]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [marg, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem marg_sum (p : (∀ i, A i) → ℝ) (i : ι) : ∑ a, marg p i a = ∑ x, p x := by
  simpa only [mul_one] using marg_mean p i (fun _ => 1)

theorem klBits_prod_decomp (p : (∀ i, A i) → ℝ) (μ : ∀ i, A i → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, 0 < p x → ∀ i, 0 < μ i (x i)) :
    klBits p (prodMass μ) = klBits p (prodMass (marg p)) +
      ∑ i, klBits (marg p i) (μ i) := by
  simp only [klBits, ← Finset.sum_div, ← add_div]
  have hm (i : ι) : ∑ a, marg p i a * Real.log (marg p i a / μ i a) =
      ∑ x, p x * Real.log (marg p i (x i) / μ i (x i)) :=
    marg_mean p i (fun a => Real.log (marg p i a / μ i a))
  simp only [hm]
  rw [Finset.sum_comm (f := fun i x => p x * Real.log (marg p i (x i) / μ i (x i))),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  have hu := hs x hx
  have hv := marg_pos p hp hx
  have pu : 0 < prodMass μ x := Finset.prod_pos fun i _ => hu i
  have pv : 0 < prodMass (marg p) x := Finset.prod_pos fun i _ => hv i
  rw [← Finset.mul_sum, ← mul_add, Real.log_div hx.ne' pu.ne', Real.log_div hx.ne' pv.ne',
    prodMass, prodMass, Real.log_prod (fun i _ => (hu i).ne'),
    Real.log_prod (fun i _ => (hv i).ne')]
  simp only [fun i => Real.log_div (hv i).ne' (hu i).ne', Finset.sum_sub_distrib]
  ring

theorem klBits_prod_ge_sum (p : (∀ i, A i) → ℝ) (μ : ∀ i, A i → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hs : ∀ x, 0 < p x → ∀ i, 0 < μ i (x i)) :
    ∑ i, klBits (marg p i) (μ i) ≤ klBits p (prodMass μ) := by
  rw [klBits_prod_decomp p μ hp hs]
  apply le_add_of_nonneg_left
  apply klBits_nonneg _ _ hp (prodMass_nonneg _ (fun _ _ => Finset.sum_nonneg fun x _ => hp x))
    hp1 (prodMass_sum _ (fun i => (marg_sum p i).trans hp1))
  exact fun x hx => Finset.prod_pos fun i _ => marg_pos p hp hx i

def coordLaw (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ) (i : ι) (a : A i) (y : Y) : ℝ :=
  marg (fun x => prodMass μ x * K x y) i a / μ i a

omit [Fintype Y] in
theorem coordLaw_mul (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (i : ι) (a : A i) (y : Y) :
    μ i a * coordLaw μ K i a y = marg (fun x => prodMass μ x * K x y) i a := by
  unfold coordLaw
  by_cases h : μ i a = 0
  · rw [h, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hz : prodMass μ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [(Finset.mem_filter.mp hx).2, h])
    rw [hz, zero_mul]
  exact mul_div_cancel₀ _ h

omit [Fintype Y] in
theorem coordLaw_output (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (i : ι) : mixture (μ i) (coordLaw μ K i) = mixture (prodMass μ) K := by
  funext y
  simp only [mixture, coordLaw_mul, marg_sum]

omit [Fintype Y] in
theorem coordLaw_posterior (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (i : ι) (y : Y) :
    posterior (μ i) (coordLaw μ K i) y = marg (posterior (prodMass μ) K y) i := by
  funext a
  simp only [posterior, coordLaw_output, coordLaw_mul, marg, ← Finset.sum_div]

omit [Fintype Y] in
theorem coordLaw_nonneg (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hK : ∀ x y, 0 ≤ K x y) (i : ι) (a : A i) (y : Y) :
    0 ≤ coordLaw μ K i a y :=
  div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (prodMass_nonneg μ hμ x) (hK x y))
    (hμ i a)

theorem sum_infoBits_le (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hK : ∀ x y, 0 ≤ K x y) :
    ∑ i, infoBits (μ i) (coordLaw μ K i) ≤ infoBits (prodMass μ) K := by
  have hpost (i : ι) := infoBits_posterior _ _ (hμ i) (coordLaw_nonneg μ K hμ hK i)
  have hp := prodMass_nonneg μ hμ
  rw [infoBits_posterior _ _ hp hK]
  simp only [hpost, coordLaw_output, coordLaw_posterior]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro y _
  rw [← Finset.mul_sum]
  rcases (mixture_nonneg _ _ hp hK y).eq_or_lt with hy | hy
  · simp [← hy]
  apply mul_le_mul_of_nonneg_left _ hy.le
  apply klBits_prod_ge_sum _ _ (fun x => div_nonneg (mul_nonneg (hp x) (hK x y)) hy.le)
    (posterior_sum _ _ hy)
  intro x hx i
  rcases (hμ i (x i)).eq_or_lt with hi | hi
  · have hz : prodMass μ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi.symm
    simp [hz] at hx
  exact hi

theorem sum_condInfoBits_le {Θ : Type} [Fintype Θ] (ν : Θ → ℝ)
    (μ : Θ → ∀ i, A i → ℝ) (K : Θ → (∀ i, A i) → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hμ : ∀ t i a, 0 ≤ μ t i a) (hK : ∀ t x y, 0 ≤ K t x y) :
    ∑ i, condInfoBits ν (fun t => μ t i) (fun t => coordLaw (μ t) (K t) i) ≤
      condInfoBits ν (fun t => prodMass (μ t)) K := by
  unfold condInfoBits
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro t _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_infoBits_le _ _ (hμ t) (hK t)) (hν t)

theorem prodMass_marg (μ : ∀ i, A i → ℝ) (hμ1 : ∀ i, ∑ a, μ i a = 1)
    (i : ι) (a : A i) : marg (prodMass μ) i a = μ i a := by
  let g := Function.update μ i (fun b => if b = a then μ i b else 0)
  have he (x : ∀ j, A j) : (if x i = a then prodMass μ x else 0) = ∏ j, g j (x j) := by
    by_cases hx : x i = a
    · rw [if_pos hx]
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, hx]
      · simp [g, hj]
    · rw [if_neg hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hx])).symm
  rw [marg, Finset.sum_filter]
  simp only [he]
  rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g, hj, hμ1]
  · simp

theorem coordLaw_sum (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (hμ1 : ∀ i, ∑ a, μ i a = 1) (hK1 : ∀ x, ∑ y, K x y = 1)
    {i : ι} {a : A i} (ha : 0 < μ i a) : ∑ y, coordLaw μ K i a y = 1 := by
  simp only [coordLaw, marg, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK1, mul_one]
  exact (div_eq_iff ha.ne').mpr (by rw [one_mul]; exact prodMass_marg μ hμ1 i a)

end Independent
end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {α β τ A B : Type*} {P : α → β → τ}

def Rectangular (P : α → β → τ) : Prop :=
  ∀ ⦃x y x' y'⦄, P x y = P x' y' → P x y' = P x y

theorem Rectangular.precomp (hP : Rectangular P) (f : A → α) (g : B → β) :
    Rectangular (fun x y => P (f x) (g y)) :=
  fun _ _ _ _ h => hP h

theorem Rectangular.swap (hP : Rectangular P) : Rectangular (fun y x => P x y) := by
  intro y x y' x' h
  exact (hP h.symm).trans h.symm

def addLeft (P : α → β → τ) (a : τ → α → A) (x : α) (y : β) : τ × A :=
  (P x y, a (P x y) x)

def addRight (P : α → β → τ) (b : τ → β → B) (x : α) (y : β) : τ × B :=
  (P x y, b (P x y) y)

theorem Rectangular.addLeft (hP : Rectangular P) (a : τ → α → A) :
    Rectangular (Reach285.addLeft P a) := by
  intro x y x' y' h
  have h₁ : P x y = P x' y' := congrArg Prod.fst h
  unfold Reach285.addLeft
  rw [hP h₁]

theorem Rectangular.addRight (hP : Rectangular P) (b : τ → β → B) :
    Rectangular (Reach285.addRight P b) := by
  intro x y x' y' h
  have h₁ : P x y = P x' y' := congrArg Prod.fst h
  have h₂ : b (P x y) y = b (P x' y') y' := congrArg Prod.snd h
  unfold Reach285.addRight
  rw [hP h₁, h₂, h₁]

def leftOK (P : α → β → τ) (t : τ) (x : α) : Prop := ∃ y, P x y = t
def rightOK (P : α → β → τ) (t : τ) (y : β) : Prop := ∃ x, P x y = t

theorem Rectangular.fiber (hP : Rectangular P) (t : τ) (x : α) (y : β) :
    P x y = t ↔ leftOK P t x ∧ rightOK P t y := by
  constructor
  · intro h
    exact ⟨⟨y,h⟩,⟨x,h⟩⟩
  · rintro ⟨⟨y',hy⟩,⟨x',hx⟩⟩
    exact (hP (hy.trans hx.symm)).trans hy

def massOn [Fintype α] (μ : α → ℝ) (E : α → Prop) : ℝ := ∑ x, if E x then μ x else 0

theorem massOn_nonneg [Fintype α] {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : α → Prop) :
    0 ≤ massOn μ E := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hμ i
  · exact le_rfl

theorem sum_massOn_partition [Fintype α] [Fintype A]
    (μ : α → ℝ) (E : α → Prop) (f : α → A) :
    ∑ a, massOn μ (fun x => E x ∧ f x = a) = massOn μ E := by
  unfold massOn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : E x <;> simp [h]

variable [Fintype α] [Fintype β]

def rectLaw (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) (t : τ) : ℝ :=
  ∑ x, ∑ y, if P x y = t then μ x * ν y else 0

theorem rectLaw_push [DecidableEq τ] (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) :
    rectLaw μ ν P = push (fun z : α × β => P z.1 z.2) (fun z => μ z.1 * ν z.2) := by
  funext t
  rw [push, Finset.sum_filter, Fintype.sum_prod_type]
  unfold rectLaw
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : P x y = t <;> simp [h]

theorem rectLaw_nonneg {μ : α → ℝ} {ν : β → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (P : α → β → τ) (t : τ) :
    0 ≤ rectLaw μ ν P t := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (hμ x) (hν y)
  · exact le_rfl

theorem sum_rectLaw [Fintype τ] (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) :
    ∑ t, rectLaw μ ν P t = (∑ x, μ x) * (∑ y, ν y) := by
  unfold rectLaw
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_comm, Finset.mul_sum]
  simp

theorem rectLaw_normalized [Fintype τ] {μ : α → ℝ} {ν : β → ℝ}
    (hμ : ∑ x, μ x = 1) (hν : ∑ y, ν y = 1) (P : α → β → τ) :
    ∑ t, rectLaw μ ν P t = 1 := by
  rw [sum_rectLaw, hμ, hν, one_mul]

theorem rectLaw_swap (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) :
    rectLaw μ ν P = rectLaw ν μ (fun y x => P x y) := by
  funext t
  unfold rectLaw
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem rectLaw_of_iff (μ : α → ℝ) (ν : β → ℝ) {t : τ} (E : α → Prop) (F : β → Prop)
    (he : ∀ x y, P x y = t ↔ E x ∧ F y) :
    rectLaw μ ν P t = massOn μ E * massOn ν F := by
  unfold rectLaw massOn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : E x <;> by_cases hy : F y <;> simp [he x y,hx,hy]

theorem rectLaw_factor (hP : Rectangular P) (μ : α → ℝ) (ν : β → ℝ) (t : τ) :
    rectLaw μ ν P t = massOn μ (leftOK P t) * massOn ν (rightOK P t) :=
  rectLaw_of_iff μ ν _ _ (hP.fiber t)

theorem rectLaw_cross (hP : Rectangular P) (μ₀ μ₁ : α → ℝ) (ν₀ ν₁ : β → ℝ) (t : τ) :
    rectLaw μ₀ ν₀ P t * rectLaw μ₁ ν₁ P t =
      rectLaw μ₁ ν₀ P t * rectLaw μ₀ ν₁ P t := by
  simp only [rectLaw_factor hP]
  ring

theorem rectLaw_addRight (hP : Rectangular P) (μ : α → ℝ) (ν : β → ℝ)
    (b : τ → β → B) (t : τ) (k : B) :
    rectLaw μ ν (addRight P b) (t,k) =
      massOn μ (leftOK P t) * massOn ν (fun y => rightOK P t y ∧ b t y = k) := by
  apply rectLaw_of_iff
  intro x y
  rw [addRight, Prod.mk.injEq, ← and_assoc, ← hP.fiber t x y]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩

variable [Fintype τ]

theorem tv_rectLaw_addRight [Fintype B] (hP : Rectangular P) (μ₀ μ₁ : α → ℝ)
    {ν : β → ℝ} (hν : ∀ y, 0 ≤ ν y) (b : τ → β → B) :
    tv (rectLaw μ₀ ν (addRight P b)) (rectLaw μ₁ ν (addRight P b)) =
      tv (rectLaw μ₀ ν P) (rectLaw μ₁ ν P) := by
  unfold tv
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [rectLaw_addRight hP, rectLaw_factor hP, ← sub_mul, abs_mul,
    abs_of_nonneg (massOn_nonneg hν _), ← Finset.mul_sum]
  rw [sum_massOn_partition ν (rightOK P t) (b t)]

theorem tv_rectLaw_addLeft [Fintype A] (hP : Rectangular P)
    {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (ν₀ ν₁ : β → ℝ) (a : τ → α → A) :
    tv (rectLaw μ ν₀ (addLeft P a)) (rectLaw μ ν₁ (addLeft P a)) =
      tv (rectLaw μ ν₀ P) (rectLaw μ ν₁ P) := by
  rw [rectLaw_swap μ ν₀ (addLeft P a), rectLaw_swap μ ν₁ (addLeft P a),
    rectLaw_swap μ ν₀ P, rectLaw_swap μ ν₁ P]
  exact tv_rectLaw_addRight hP.swap ν₀ ν₁ hμ a

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem IsLaw.mix {μ : X → ℝ} {K : X → Y → ℝ} (hμ : IsLaw μ) (hK : ∀ i, IsLaw (K i)) :
    IsLaw (mixture μ K) :=
  ⟨mixture_nonneg _ _ hμ.nonneg (fun i => (hK i).nonneg),
    mixture_sum _ _ hμ.mass (fun i => (hK i).mass)⟩

theorem IsLaw.info_nonneg {μ : X → ℝ} {K : X → Y → ℝ}
    (hμ : IsLaw μ) (hK : ∀ i, IsLaw (K i)) : 0 ≤ infoBits μ K :=
  infoBits_nonneg _ _ hμ.nonneg hμ.mass (fun i => (hK i).nonneg) (fun i => (hK i).mass)

theorem IsLaw.rect {τ : Type} [Fintype τ] {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (P : X → Y → τ) : IsLaw (rectLaw μ ν P) :=
  ⟨rectLaw_nonneg hμ.nonneg hν.nonneg P, rectLaw_normalized hμ.mass hν.mass P⟩

theorem hellingerSq_via_center {p q r : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hr : IsLaw r) (hs : ∀ y, 0 < p y → 0 < r y) (ht : ∀ y, 0 < q y → 0 < r y) :
    hellingerSq p q ≤ Real.log 2 * (klBits p r + klBits q r) := by
  have a : hellingerSq p r ≤ Real.log 2 * klBits p r / 2 :=
    hellingerSq_le_kl p r hp.nonneg hr.nonneg hp.mass hs
  have b : hellingerSq q r ≤ Real.log 2 * klBits q r / 2 :=
    hellingerSq_le_kl q r hq.nonneg hr.nonneg hq.mass ht
  have h := hellinger_triangle hp hr hq
  have hu := pow_le_pow_left₀ (show 0 ≤ hellinger p q from Real.sqrt_nonneg _) h 2
  have h2 := sq_nonneg (hellinger p r - hellinger r q)
  rw [hellingerSq_comm q r] at b
  nlinarith only [a, b, hu, h2, hellinger_squared hp hq, hellinger_squared hp hr,
    hellinger_squared hr hq]

namespace TwoSite

abbrev Pair := Bool × Bool

def unif : Pair → ℝ := fun _ => 1/4

theorem unif_law : IsLaw unif := by
  constructor
  · intro i; norm_num [unif]
  · norm_num [unif, Fintype.sum_prod_type, Fintype.sum_bool]

theorem corners_le (f : Pair → ℝ) (hf : ∀ u, 0 ≤ f u) :
    f (false,false) + f (true,true) ≤ 4 * ∑ u, unif u * f u := by
  simp only [unif, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith [hf (false,true), hf (true,false)]

theorem corners_hellinger (K : Pair → Y → ℝ) (hK : ∀ u, IsLaw (K u)) :
    hellingerSq (K (false,false)) (K (true,true)) ≤ 4 * Real.log 2 * infoBits unif K := by
  have h := unif_law.mix hK
  have hs (u : Pair) (y : Y) (hy : 0 < K u y) : 0 < mixture unif K y :=
    mixture_pos unif K unif_law.nonneg (fun i => (hK i).nonneg)
      (x := u) (by norm_num [unif]) hy
  have hn (u : Pair) := klBits_nonneg _ _ (hK u).nonneg h.nonneg (hK u).mass h.mass (hs u)
  refine (hellingerSq_via_center (hK _) (hK _) h (hs _) (hs _)).trans ?_
  have hδ := corners_le (fun u => klBits (K u) (mixture unif K)) hn
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hδ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem switch_sq {p₀₀ p₁₀ p₀₁ p₁₁ : Y → ℝ} (h₀₀ : IsLaw p₀₀) (h₁₀ : IsLaw p₁₀)
    (h₀₁ : IsLaw p₀₁) (h₁₁ : IsLaw p₁₁) (h : ∀ y, p₀₀ y * p₁₁ y = p₁₀ y * p₀₁ y) :
    (tv p₁₀ p₁₁)^2 ≤ 10 * (hellingerSq p₀₀ p₁₀ + hellingerSq p₀₀ p₀₁) := by
  have ht := hellinger_triangle h₁₀ h₀₀ h₁₁
  rw [hellinger_cut_paste _ _ _ _ h] at ht
  have hu : hellinger p₁₀ p₁₁ ≤ 2 * hellinger p₁₀ p₀₀ + hellinger p₀₀ p₀₁ := by
    linarith [hellinger_triangle h₁₀ h₀₀ h₀₁]
  have hsq := pow_le_pow_left₀ (show 0 ≤ hellinger p₁₀ p₁₁ from Real.sqrt_nonneg _) hu 2
  have hv : tv p₁₀ p₁₁ ^ 2 ≤ 2 * hellingerSq p₁₀ p₁₁ :=
    tv_sq_le_two_hellingerSq _ _ h₁₀.nonneg h₁₁.nonneg h₁₀.mass h₁₁.mass
  rw [hellingerSq_comm p₀₀ p₁₀]
  nlinarith only [hv, hsq, hellinger_squared h₁₀ h₁₁, hellinger_squared h₁₀ h₀₀,
    hellinger_squared h₀₀ h₀₁, sq_nonneg (hellinger p₁₀ p₀₀ - 2 * hellinger p₀₀ p₀₁)]

def channel {τ : Type} (μ : Pair → X → ℝ) (ν : Pair → Y → ℝ) (P : X → Y → τ)
    (σ u : Pair) : τ → ℝ :=
  rectLaw (μ (σ.1 && u.1, σ.2 && u.2)) (ν (!σ.1 && u.1, !σ.2 && u.2)) P

variable {τ : Type} [Fintype τ] {μ : Pair → X → ℝ} {ν : Pair → Y → ℝ}
  {P : X → Y → τ}

def cost (μ : Pair → X → ℝ) (ν : Pair → Y → ℝ) (P : X → Y → τ) : ℝ :=
  ∑ σ, unif σ * infoBits unif (channel μ ν P σ)

theorem switch_information_sq (hμ : ∀ u, IsLaw (μ u)) (hν : ∀ u, IsLaw (ν u))
    (hP : Rectangular P) :
    tv (rectLaw (μ (true,true)) (ν (false,false)) P)
       (rectLaw (μ (true,true)) (ν (true,true)) P) ^ 2 ≤
      160 * Real.log 2 * cost μ ν P := by
  have hK (σ u : Pair) : IsLaw (channel μ ν P σ u) := (hμ _).rect (hν _) P
  have hI := corners_le (fun σ => infoBits unif (channel μ ν P σ))
    (fun σ => unif_law.info_nonneg (hK σ))
  have hc := mul_le_mul_of_nonneg_left hI
    (show 0 ≤ Real.log 2 from (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  have hA := corners_hellinger _ (hK (true,true))
  have hB := corners_hellinger _ (hK (false,false))
  have hs := switch_sq ((hμ (false,false)).rect (hν (false,false)) P)
    ((hμ (true,true)).rect (hν (false,false)) P)
    ((hμ (false,false)).rect (hν (true,true)) P)
    ((hμ (true,true)).rect (hν (true,true)) P) (rectLaw_cross hP _ _ _ _)
  change hellingerSq (rectLaw (μ (false,false)) (ν (false,false)) P)
    (rectLaw (μ (true,true)) (ν (false,false)) P) ≤
      4 * Real.log 2 * infoBits unif (channel μ ν P (true,true)) at hA
  change hellingerSq (rectLaw (μ (false,false)) (ν (false,false)) P)
    (rectLaw (μ (false,false)) (ν (true,true)) P) ≤
      4 * Real.log 2 * infoBits unif (channel μ ν P (false,false)) at hB
  unfold cost
  linarith only [hs, hA, hB, hc]

end TwoSite
end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap

namespace LogBound

def minor (x : ℝ) : ℝ := (x-1)*(5*x+1)/(2*x*(x+2))
def err (x : ℝ) : ℝ := (x-1)^2/x

theorem minor_square {x : ℝ} (hx : 0 < x) : minor (x^2) ≤ 2 * minor x := by
  have he : 2 * minor x - minor (x^2) =
      (x-1)^4*(5*x+2)/(2*x^2*(x+2)*(x^2+2)) := by
    unfold minor
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

theorem err_square {x : ℝ} (hx : 0 < x) : 4 * err x ≤ err (x^2) := by
  have he : err (x^2) - 4 * err x = (x-1)^4/x^2 := by
    unfold err
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

theorem initial {x : ℝ} (hx : 0 < x) : minor x - Real.log x ≤ err x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have he : err x - (minor x + x⁻¹ - 1) = (x-1)^2*(2*x+1)/(2*x*(x+2)) := by
    unfold minor err
    field_simp
    ring
  have hn : 0 ≤ (x-1)^2*(2*x+1)/(2*x*(x+2)) := by positivity
  linarith

theorem scaled (n : Nat) {x : ℝ} (hx : 0 < x) :
    2^n * (minor x - Real.log x) ≤ err x := by
  induction n generalizing x with
  | zero => simpa using initial hx
  | succ n ih =>
    have hy := Real.sqrt_pos.mpr hx
    have hm := minor_square hy
    have he := err_square hy
    rw [Real.sq_sqrt hx.le] at hm he
    have hi := ih hy
    rw [Real.log_sqrt hx.le] at hi
    rw [pow_succ]
    linarith only [hi, he, mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^n by positivity)]

theorem minor_le_log {x : ℝ} (hx : 0 < x) : minor x ≤ Real.log x := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (err x / (minor x - Real.log x))
    (show (1:ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (scaled n hx)) ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)

end LogBound

theorem pinsker_atom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) (v : ℝ) :
    p - q + 2*v*|p-q| - (2/3)*v^2*(p+2*q) ≤ p * Real.log (p/q) := by
  rcases hp.eq_or_lt with he | h
  · subst p
    rw [zero_sub, abs_neg, abs_of_nonneg hq, zero_mul]
    nlinarith only [hq, mul_nonneg hq (sq_nonneg (4*v-3))]
  have hk := hs h
  have hc := mul_le_mul_of_nonneg_left (LogBound.minor_le_log (div_pos h hk)) hp
  have he : p * LogBound.minor (p/q) = p - q + 3*(p-q)^2/(2*(p+2*q)) := by
    unfold LogBound.minor
    field_simp
    ring
  rw [he] at hc
  apply le_trans _ hc
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have hsq := sq_nonneg (3 * |p-q| - 2*v*(p+2*q))
  nlinarith only [hsq, sq_abs (p-q)]

variable {Y : Type} [Fintype Y] {p q : Y → ℝ}

theorem pinsker_bits (hp : IsLaw p) (hq : IsLaw q) (hs : ∀ y, 0 < p y → 0 < q y) :
    tv p q ^ 2 ≤ Real.log 2 * klBits p q / 2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    pinsker_atom (hp.nonneg y) (hq.nonneg y) (hs y) (tv p q)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.mass, hq.mass] at he
  rw [klBits, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  unfold tv at *
  linarith

theorem tv_nonneg (p q : Y → ℝ) : 0 ≤ tv p q := by
  unfold tv
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_symm (p q : Y → ℝ) : tv p q = tv q p := by
  unfold tv
  exact congrArg (fun x : ℝ => x/2) (Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _))

theorem tv_triangle (p q r : Y → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => abs_sub_le _ _ _)) (by norm_num)

def fairBit : Bool → ℝ := fun _ => 1/2

theorem fairBit_law : IsLaw fairBit := by
  constructor
  · intro b; norm_num [fairBit]
  · norm_num [Fintype.sum_bool, fairBit]

theorem fairBit_information (K : Bool → Y → ℝ) (hK : ∀ b, IsLaw (K b)) :
    tv (K false) (K true) ^ 2 ≤ 2 * Real.log 2 * infoBits fairBit K := by
  let m := mixture fairBit K
  have hm : IsLaw m := fairBit_law.mix hK
  have hk (b : Bool) := pinsker_bits (hK b) hm fun _ hy =>
    mixture_pos fairBit K fairBit_law.nonneg (fun u => (hK u).nonneg)
      (x := b) (by norm_num [fairBit]) hy
  have ht := tv_triangle (K false) m (K true)
  rw [tv_symm m (K true)] at ht
  have hu := pow_le_pow_left₀ (tv_nonneg _ _) ht 2
  have hI : infoBits fairBit K = 1/2 * klBits (K true) m + 1/2 * klBits (K false) m := by
    rw [infoBits, Fintype.sum_bool]
    rfl
  rw [hI]
  nlinarith only [hk false, hk true, hu, sq_nonneg (tv (K false) m - tv (K true) m)]

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]

theorem tv_positive_part {p q : T → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    tv p q = ∑ i, max (p i - q i) 0 := by
  have he (i : T) : |p i - q i| = 2 * max (p i - q i) 0 - (p i - q i) := by
    rcases le_total (p i - q i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  simp only [tv, he, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.mass, hq.mass]
  ring

theorem move_atom {a a' b b' : ℝ} (ha' : 0 ≤ a') (hb : 0 ≤ b) :
    max (a*b - a'*b) 0 ≤ max (a*b - a*b') 0 + max (a*b' - a'*b') 0 := by
  apply max_le _ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_total a a' with h | h
  · exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h hb))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_total b b' with g | g
  · have he := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h)
    linarith only [he, le_max_right (a*b-a*b') 0, le_max_left (a*b'-a'*b') 0]
  · have he := mul_le_mul_of_nonneg_left g ha'
    linarith only [he, le_max_left (a*b-a*b') 0, le_max_left (a*b'-a'*b') 0]

theorem move_rect {μ₀ μ₁ : X → ℝ} {ν ν' : Y → ℝ} {P : X → Y → T}
    (h₀ : IsLaw μ₀) (h₁ : IsLaw μ₁) (hν : IsLaw ν) (hν' : IsLaw ν')
    (hP : Rectangular P) :
    tv (rectLaw μ₀ ν P) (rectLaw μ₁ ν P) ≤
    tv (rectLaw μ₀ ν P) (rectLaw μ₀ ν' P) + tv (rectLaw μ₀ ν' P) (rectLaw μ₁ ν' P) := by
  rw [tv_positive_part (h₀.rect hν P) (h₁.rect hν P),
    tv_positive_part (h₀.rect hν P) (h₀.rect hν' P),
    tv_positive_part (h₀.rect hν' P) (h₁.rect hν' P), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [rectLaw_factor hP]
  exact move_atom (massOn_nonneg h₁.nonneg _) (massOn_nonneg hν.nonneg _)

theorem move_via_both {μ : Bool → X → ℝ} {ν ν' νboth : Y → ℝ} {P : X → Y → T}
    (hμ : ∀ z, IsLaw (μ z)) (hν : IsLaw ν) (hν' : IsLaw ν')
    (hP : Rectangular P) :
    tv (rectLaw (μ false) ν P) (rectLaw (μ true) ν P) ≤
      tv (rectLaw (μ false) ν P) (rectLaw (μ false) νboth P) +
      tv (rectLaw (μ false) ν' P) (rectLaw (μ false) νboth P) +
      tv (rectLaw (μ false) ν' P) (rectLaw (μ true) ν' P) := by
  apply (move_rect (hμ _) (hμ _) hν hν' hP).trans
  apply add_le_add_left
  rw [tv_symm (rectLaw _ ν' P) (rectLaw _ νboth P)]
  exact tv_triangle _ _ _

theorem tv_mix_le {μ : X → ℝ} (hμ : IsLaw μ) (p q : X → T → ℝ) :
    tv (mixture μ p) (mixture μ q) ≤ ∑ i, μ i * tv (p i) (q i) := by
  unfold tv mixture
  simp only [← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  simp only [← mul_sub, abs_mul, abs_of_nonneg (hμ.nonneg _)]

theorem average_cost {μ ν f c : X → ℝ} {D C L : ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdom : ∀ i, ν i ≤ D * μ i) 
    (hf : ∀ i, (f i)^2 ≤ C * c i) (hL : ∑ i, μ i * c i ≤ L) :
    ∑ i, ν i * f i ≤ Real.sqrt (C * (D * L)) := by
  calc
    _ ≤ Reweight.mean ν (fun i => |f i|) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hν.nonneg i)
    _ ≤ _ := (Reweight.mean_abs_le hν.nonneg hν.mass f).trans (Real.sqrt_le_sqrt (by
      calc
        _ ≤ ∑ i, C * (D * (μ i * c i)) := by
          apply Finset.sum_le_sum
          intro i _
          exact (mul_le_mul (hdom i) (hf i) (sq_nonneg _) (mul_nonneg hD (hμ.nonneg i))).trans_eq
            (by ring)
        _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hD) hC))

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap Independent Reweight

variable {d : Nat} {Θ Y : Type} [Fintype Θ] [Fintype Y]

def randomSite (d : Nat) (μ : Θ → ℝ) (u : Θ × Site d) : ℝ := μ u.1 / (d:ℝ)^2

theorem randomSite_law (hd : 0 < d) {μ : Θ → ℝ} (hμ : IsLaw μ) :
    IsLaw (randomSite d μ) := by
  constructor
  · intro u; exact div_nonneg (hμ.nonneg _) (sq_nonneg _)
  · rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl ?_) hμ.mass
    intro t _
    simp only [randomSite, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp

theorem randomSite_average (μ : Θ → ℝ) (c : Θ → Site d → ℝ) :
    ∑ u, randomSite d μ u * c u.1 u.2 =
      (∑ i, ∑ t, μ t * c t i)/(d:ℝ)^2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun i t => μ t * c t i)]
  simp only [randomSite, div_mul_eq_mul_div, Finset.sum_div]

abbrev MatrixIn (d : Nat) := Site d → Bool

def matrixPrior (d : Nat) : MatrixIn d → ℝ :=
  prodMass (A := fun _ : Site d => Bool) (fun _ => fairBit)

def entryChannel (K : Θ → MatrixIn d → Y → ℝ) (u : Θ × Site d) : Bool → Y → ℝ :=
  coordLaw (A := fun _ : Site d => Bool) (fun _ => fairBit) (K u.1) u.2

omit [Fintype Θ] in
theorem entryChannel_law {K : Θ → MatrixIn d → Y → ℝ} (hK : ∀ t x, IsLaw (K t x))
    (u : Θ × Site d) (b : Bool) : IsLaw (entryChannel K u b) := by
  refine ⟨coordLaw_nonneg (A := fun _ : Site d => Bool) (fun _ => fairBit) _
    (fun _ => fairBit_law.nonneg) (fun x => (hK _ x).nonneg) _ b, ?_⟩
  exact coordLaw_sum (A := fun _ : Site d => Bool) (fun _ => fairBit) _
    (fun _ => fairBit_law.mass) (fun x => (hK _ x).mass) (by norm_num [fairBit])

end
end Reach285
end

section

namespace Reach285.Matching
noncomputable section
open TwoSite Independent

variable {d : Nat} {Y : Type}

abbrev Config (d : Nat) := Fin d → Pair

def prior (d : Nat) : Config d → ℝ :=
  prodMass (A := fun _ : Fin d => Pair) (fun _ => unif)

theorem prior_law (d : Nat) : IsLaw (prior d) :=
  ⟨prodMass_nonneg _ (fun _ => unif_law.nonneg), prodMass_sum _ (fun _ => unif_law.mass)⟩

def probe (i j : Fin d) (x : Config d) : Pair := ((x i).1, (x j).2)

def put (i j : Fin d) (u : Pair) (x : Config d) : Config d := fun h =>
  (if h = i then u.1 else (x h).1, if h = j then u.2 else (x h).2)

theorem probe_put (i j : Fin d) (u : Pair) (x : Config d) : probe i j (put i j u x) = u := by
  simp [probe,put]

theorem put_restore (i j : Fin d) (u : Pair) (x : Config d) :
    put i j (probe i j x) (put i j u x) = x := by
  funext h
  apply Prod.ext
  · by_cases hi : h = i <;> simp [put,probe,hi]
  · by_cases hj : h = j <;> simp [put,probe,hj]

def exchange (i j : Fin d) : Equiv.Perm (Pair × Config d) where
  toFun w := (probe i j w.2, put i j w.1 w.2)
  invFun w := (probe i j w.2, put i j w.1 w.2)
  left_inv _ := Prod.ext (probe_put ..) (put_restore ..)
  right_inv _ := Prod.ext (probe_put ..) (put_restore ..)

theorem resample_pair (i j : Fin d) (f : Config d → ℝ) :
    ∑ u, unif u * (∑ x, prior d x * f (put i j u x)) = ∑ x, prior d x * f x := by
  have he := Equiv.sum_comp (exchange i j)
    (fun w : Pair × Config d => unif w.1 * (prior d w.2 * f w.2))
  change (∑ w : Pair × Config d, unif w.1 * (prior d w.2 * f (put i j w.1 w.2))) = _ at he
  conv_lhs at he => rw [Fintype.sum_prod_type]
  conv_rhs at he => rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum] at he
  rw [he, ← Finset.sum_mul, unif_law.mass, one_mul]

def pairChannel (K : Config d → Y → ℝ) (i j : Fin d) (u : Pair) : Y → ℝ :=
  mixture (prior d) (fun x => K (put i j u x))

theorem pairChannel_joint (K : Config d → Y → ℝ) (i j : Fin d) (u : Pair) (y : Y) :
    unif u * pairChannel K i j u y =
      ∑ x ∈ Finset.univ.filter (fun x => probe i j x = u), prior d x * K x y := by
  have he := resample_pair i j (fun x => if probe i j x = u then K x y else 0)
  rw [Finset.sum_filter]
  simp only [probe_put, mul_ite_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq'] at he
  exact he

section Cyclic
variable [NeZero d]

def unpack (k : Fin d) : Equiv.Perm (Config d) where
  toFun x i := ((x i).1, (x (i-k)).2)
  invFun x i := ((x i).1, (x (i+k)).2)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem probe_unpack (k i : Fin d) (x : Config d) :
    probe i (i+k) (unpack k x) = x i := by
  simp [probe, unpack]

theorem pairChannel_coord (K : Config d → Y → ℝ) (k i : Fin d) :
    pairChannel K i (i+k) =
      coordLaw (A := fun _ : Fin d => Pair) (fun _ => unif) (fun x => K (unpack k x)) i := by
  funext u y
  apply mul_left_cancel₀ (show unif u ≠ 0 by norm_num [unif])
  rw [pairChannel_joint, coordLaw_mul (A := fun _ : Fin d => Pair) (fun _ => unif)
    (fun x => K (unpack k x)) i u y, marg, Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (unpack k)
    (fun x => if probe i (i+k) x = u then prior d x * K x y else 0)]
  simp only [probe_unpack]
  rfl

theorem mixture_unpack (K : Config d → Y → ℝ) (k : Fin d) :
    mixture (prior d) (fun x => K (unpack k x)) = mixture (prior d) K := by
  funext y
  exact Equiv.sum_comp (unpack k) (fun x => prior d x * K x y)

variable [Fintype Y]

theorem infoBits_unpack (K : Config d → Y → ℝ) (k : Fin d) :
    infoBits (prior d) (fun x => K (unpack k x)) = infoBits (prior d) K := by
  rw [infoBits, infoBits, mixture_unpack]
  exact Equiv.sum_comp (unpack k) (fun x => prior d x * klBits (K x) (mixture (prior d) K))

theorem matching_bound (K : Config d → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) (k : Fin d) :
    ∑ i, infoBits unif (pairChannel K i (i+k)) ≤ infoBits (prior d) K := by
  simp only [pairChannel_coord]
  exact (sum_infoBits_le (A := fun _ : Fin d => Pair) (fun _ => unif)
    (fun x => K (unpack k x)) (fun _ => unif_law.nonneg) (fun _ => hK _)).trans_eq
      (infoBits_unpack K k)

theorem sum_offsets (f : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, f i j = ∑ k, ∑ i, f i (i+k) := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft i) (f i)).symm

end Cyclic

variable [Fintype Y]

theorem sum_pair_info (hd : 0 < d) (K : Config d → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) :
    ∑ i, ∑ j, infoBits unif (pairChannel K i j) ≤ d * infoBits (prior d) K := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [sum_offsets]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun k _ => matching_bound K hK k)

variable {Θ : Type} [Fintype Θ]

theorem sum_cond_pair_info (hd : 0 < d) (ν : Θ → ℝ) (K : Θ → Config d → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hK : ∀ t x y, 0 ≤ K t x y) :
    ∑ i, ∑ j, condInfoBits ν (fun _ => unif) (fun t => pairChannel (K t) i j) ≤
      d * condInfoBits ν (fun _ => prior d) K := by
  unfold condInfoBits
  simp only [Finset.sum_comm (f := fun j t => ν t * infoBits unif (pairChannel (K t) _ j))]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t _
  simp only [← Finset.mul_sum]
  rw [mul_left_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_pair_info hd _ (hK t)) (hν t)

section Marked

def splice (m v w : Config d) : Config d := fun i =>
  (if (m i).1 then (v i).1 else (w i).1, if (m i).2 then (v i).2 else (w i).2)

def alice (m x : Config d) : Config d :=
  fun h => ((m h).1 && (x h).1, (m h).2 && (x h).2)

def bob (m x : Config d) : Config d :=
  fun h => (!(m h).1 && (x h).1, !(m h).2 && (x h).2)

theorem splice_twice (m v w : Config d) : splice m (splice m v w) (splice m w v) = v := by
  funext h
  cases h₁ : (m h).1 <;> cases h₂ : (m h).2 <;> simp [splice,h₁,h₂]

def spliceEquiv (m : Config d) : Equiv.Perm (Config d × Config d) where
  toFun z := (splice m z.1 z.2, splice m z.2 z.1)
  invFun z := (splice m z.1 z.2, splice m z.2 z.1)
  left_inv _ := Prod.ext (splice_twice ..) (splice_twice ..)
  right_inv _ := Prod.ext (splice_twice ..) (splice_twice ..)

theorem alice_splice (m v w : Config d) : alice m (splice m v w) = alice m v := by
  funext h
  cases h₁ : (m h).1 <;> cases h₂ : (m h).2 <;> simp [alice,splice,h₁,h₂]

theorem bob_splice (m v w : Config d) : bob m (splice m v w) = bob m w := by
  funext h
  cases h₁ : (m h).1 <;> cases h₂ : (m h).2 <;> simp [bob,splice,h₁,h₂]

theorem marked_independent (m : Config d) (f g : Config d → ℝ) :
    ∑ x, prior d x * (f (alice m x) * g (bob m x)) =
      (∑ v, prior d v * f (alice m v)) * (∑ w, prior d w * g (bob m w)) := by
  have he := Equiv.sum_comp (spliceEquiv m) (fun z : Config d × Config d =>
    prior d z.1 * f (alice m z.1) * (prior d z.2 * g (bob m z.1)))
  change (∑ z : Config d × Config d, prior d z.1 * f (alice m (splice m z.1 z.2)) *
    (prior d z.2 * g (bob m (splice m z.1 z.2)))) = _ at he
  simp only [Fintype.sum_prod_type, alice_splice, bob_splice] at he
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [he]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, (prior_law d).mass, one_mul, mul_assoc]

theorem alice_put (m x : Config d) (i j : Fin d) (σ u : Pair) :
    alice (put i j σ m) (put i j u x) = put i j (σ.1 && u.1, σ.2 && u.2) (alice m x) := by
  funext h
  apply Prod.ext
  · by_cases hi : h = i <;> simp [put,alice,hi]
  · by_cases hj : h = j <;> simp [put,alice,hj]

theorem bob_put (m x : Config d) (i j : Fin d) (σ u : Pair) :
    bob (put i j σ m) (put i j u x) = put i j (!σ.1 && u.1, !σ.2 && u.2) (bob m x) := by
  funext h
  apply Prod.ext
  · by_cases hi : h = i <;> simp [put,bob,hi]
  · by_cases hj : h = j <;> simp [put,bob,hj]

variable {X Z : Type} [Fintype X] [Fintype Z]

theorem massOn_mixture (K : Config d → X → ℝ) (E : X → Prop) :
    massOn (mixture (prior d) K) E = ∑ x, prior d x * massOn (K x) E := by
  unfold mixture massOn
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases he : E v <;> simp [he]

def experiment (f : Config d → X → ℝ) (g : Config d → Z → ℝ) (P : X → Z → Y)
    (m x : Config d) : Y → ℝ := rectLaw (f (alice m x)) (g (bob m x)) P

def leftPair (f : Config d → X → ℝ) (m : Config d) (i j : Fin d) (u : Pair) : X → ℝ :=
  mixture (prior d) (fun x => f (put i j u (alice m x)))

def rightPair (g : Config d → Z → ℝ) (m : Config d) (i j : Fin d) (u : Pair) : Z → ℝ :=
  mixture (prior d) (fun x => g (put i j u (bob m x)))

variable {P : X → Z → Y} {f : Config d → X → ℝ} {g : Config d → Z → ℝ}

omit [Fintype Y] in

theorem pairChannel_switch (hP : Rectangular P) (f : Config d → X → ℝ)
    (g : Config d → Z → ℝ) (m : Config d) (i j : Fin d) (σ : Pair) :
    pairChannel (experiment f g P (put i j σ m)) i j =
      channel (leftPair f m i j) (rightPair g m i j) P σ := by
  funext u y
  rw [pairChannel, mixture, channel]
  simp only [experiment, alice_put, bob_put, rectLaw_factor hP, leftPair, rightPair,
    massOn_mixture]
  exact marked_independent m
    (fun x => massOn (f (put i j (σ.1 && u.1, σ.2 && u.2) x)) (leftOK P y))
    (fun x => massOn (g (put i j (!σ.1 && u.1, !σ.2 && u.2) x)) (rightOK P y))

theorem cost_eq_cond (hP : Rectangular P) (f : Config d → X → ℝ)
    (g : Config d → Z → ℝ) (i j : Fin d) :
    ∑ m, prior d m * cost (leftPair f m i j) (rightPair g m i j) P =
      condInfoBits (prior d) (fun _ => unif) (fun m => pairChannel (experiment f g P m) i j) := by
  rw [condInfoBits, ← resample_pair i j (fun m =>
    infoBits unif (pairChannel (experiment f g P m) i j))]
  simp only [pairChannel_switch hP, cost, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun m _ => ?_
  exact mul_left_comm ..

theorem sum_switch_cost (hd : 0 < d) (hf : ∀ x, IsLaw (f x)) (hg : ∀ x, IsLaw (g x))
    (hP : Rectangular P) :
    ∑ i, ∑ j, ∑ m, prior d m * cost (leftPair f m i j) (rightPair g m i j) P ≤
      d * condInfoBits (prior d) (fun _ => prior d) (experiment f g P) := by
  simp only [cost_eq_cond hP]
  exact sum_cond_pair_info hd (prior d) _ (prior_law d).nonneg
    (fun _ _ => ((hf _).rect (hg _) P).nonneg)

theorem average_switch_cost (hd : 0 < d) (ν : Θ → ℝ)
    (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ) (P : Θ → X → Z → Y)
    (hν : ∀ t, 0 ≤ ν t) (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) {L : ℝ}
    (hL : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L) :
    (∑ t, ν t * (∑ i, ∑ j, ∑ m, prior d m *
      cost (leftPair (f t) m i j) (rightPair (g t) m i j) (P t))) / (d:ℝ)^2 ≤ L/d := by
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
  rw [show L/d*(d:ℝ)^2 = d*L by field_simp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (d:ℝ)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_switch_cost hd (hf t) (hg t) (hP t)) (hν t)

abbrev Trial (Θ : Type) (d : Nat) := Θ × Fin d × Fin d × Config d

def trialLaw (d : Nat) (ν : Θ → ℝ) (r : Trial Θ d) : ℝ :=
  ν r.1 * prior d r.2.2.2 / (d:ℝ)^2

theorem trialLaw_isLaw (hd : 0 < d) {ν : Θ → ℝ} (hν : IsLaw ν) :
    IsLaw (trialLaw d ν) := by
  constructor
  · intro r
    exact div_nonneg (mul_nonneg (hν.nonneg r.1) ((prior_law d).nonneg _)) (sq_nonneg _)
  · simp only [trialLaw, Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.mul_sum,
      (prior_law d).mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hν.mass]
    field_simp

def switchCost (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ) (P : Θ → X → Z → Y)
    (r : Trial Θ d) : ℝ :=
  let (t,i,j,m) := r
  cost (leftPair (f t) m i j) (rightPair (g t) m i j) (P t)

theorem trial_cost (hd : 0 < d) {ν : Θ → ℝ}
    {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ} {P : Θ → X → Z → Y}
    (hν : IsLaw ν) (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) {L : ℝ}
    (hL : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L) :
    ∑ r, trialLaw d ν r * switchCost f g P r ≤ L/d := by
  simp only [trialLaw, switchCost, Fintype.sum_prod_type, div_mul_eq_mul_div, mul_assoc,
    ← Finset.sum_div, ← Finset.mul_sum]
  exact average_switch_cost hd ν f g P hν.nonneg hf hg hP hL

variable {A : Type} [Fintype A]

def switchGap (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ) (P : Θ → X → Z → Y)
    (a : Θ → Y → X → A) (r : Trial Θ d) : ℝ :=
  let (t,i,j,m) := r
  let μ := leftPair (f t) m i j (true,true)
  let ξ := rightPair (g t) m i j
  let T := addLeft (P t) (a t)
  OutputGap.tv (rectLaw μ (ξ (false,false)) T) (rectLaw μ (ξ (true,true)) T)

omit [Fintype Θ] in
theorem switchGap_sq {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ}
    {P : Θ → X → Z → Y}
    (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) (a : Θ → Y → X → A) (r : Trial Θ d) :
    (switchGap f g P a r)^2 ≤ 160 * Real.log 2 * switchCost f g P r := by
  obtain ⟨t,i,j,m⟩ := r
  have hl : ∀ u, IsLaw (leftPair (f t) m i j u) := fun _ =>
    (prior_law d).mix fun _ => hf t _
  have hr : ∀ u, IsLaw (rightPair (g t) m i j u) := fun _ =>
    (prior_law d).mix fun _ => hg t _
  simp only [switchGap, switchCost, tv_rectLaw_addLeft (hP t) (hl _).nonneg]
  exact switch_information_sq hl hr (hP t)

theorem average_switch_gap (hd : 0 < d) {ν : Θ → ℝ} {ρ : Trial Θ d → ℝ}
    {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ} {P : Θ → X → Z → Y}
    (hν : IsLaw ν) (hρ : IsLaw ρ) (hdom : ∀ r, ρ r ≤ 2 * trialLaw d ν r)
    (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) (a : Θ → Y → X → A) {L : ℝ}
    (hL : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L) :
    ∑ r, ρ r * switchGap f g P a r ≤ Real.sqrt (320 * Real.log 2 * L / d) := by
  rw [show 320 * Real.log 2 * L / d = 160 * Real.log 2 * (2 * (L/d)) by ring]
  exact average_cost (trialLaw_isLaw hd hν) hρ (by norm_num)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    hdom (switchGap_sq hf hg hP a) (trial_cost hd hν hf hg hP hL)

end Marked

section Matrix
variable {M U : Type} [Fintype M] [Fintype U]

theorem condition_matrix_le {ν : Θ → ℝ} {ξ : Θ → M → ℝ}
    (hν : IsLaw ν) (hξ : ∀ t, IsLaw (ξ t))
    (K : Θ × M → Config d → Config d → Y → ℝ)
    (hK : ∀ t m x, IsLaw (K t m x)) :
    ∑ t : Θ × M, (ν t.1 * ξ t.1 t.2) * condInfoBits (prior d) (fun _ => prior d) (K t) ≤
      ∑ t, ν t * condInfoBits (prior d)
        (fun _ (z : M × Config d) => ξ t z.1 * prior d z.2)
        (fun m z => K (t,z.1) m z.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hν.nonneg t)
  unfold condInfoBits
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [mul_left_comm (ξ t _) (prior d m), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ((prior_law d).nonneg m)
  exact condInfoBits_le_joint (ξ t) (fun _ => prior d) (fun v => K (t,v) m)
    (hξ t).nonneg (hξ t).mass (fun _ => (prior_law d).nonneg) (fun _ => (prior_law d).mass)
    (fun _ x => (hK _ m x).nonneg) (fun _ x => (hK _ m x).mass)

omit [Fintype Y] in
theorem push_expect [DecidableEq U] (g : M → U) (μ : M → ℝ) (f : U → ℝ) :
    ∑ u, OutputGap.push g μ u * f u = ∑ x, μ x * f (g x) := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => μ x * f (g x))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [OutputGap.push, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem infoBits_push [DecidableEq U] (g : M → U) (μ : M → ℝ) (K : U → Y → ℝ) :
    infoBits (OutputGap.push g μ) K = infoBits μ (fun x => K (g x)) := by
  have hm : mixture (OutputGap.push g μ) K = mixture μ (fun x => K (g x)) := by
    funext y
    exact push_expect g μ (fun u => K u y)
  rw [infoBits, infoBits, hm]
  exact push_expect g μ _

theorem condition_matrix_raw [DecidableEq U] {ν : Θ → ℝ} {ξ : Θ → M → ℝ}
    (hν : IsLaw ν) (hξ : ∀ t, IsLaw (ξ t))
    (g : Θ → Config d → M × Config d → U)
    (K : Θ → Config d → U → Y → ℝ) (hK : ∀ t m u, IsLaw (K t m u)) :
    ∑ t : Θ × M, (ν t.1 * ξ t.1 t.2) * condInfoBits (prior d) (fun _ => prior d)
      (fun m x => K t.1 m (g t.1 m (t.2,x))) ≤
      ∑ t, ν t * condInfoBits (prior d)
        (fun m => OutputGap.push (g t m) (fun z => ξ t z.1 * prior d z.2)) (K t) := by
  simp only [condInfoBits, infoBits_push]
  exact condition_matrix_le hν hξ (fun t m x => K t.1 m (g t.1 m (t.2,x)))
    (fun _ _ _ => hK _ _ _)

end Matrix
end
end Reach285.Matching
end

section

namespace Reach285
noncomputable section
open OutputGap Reweight

theorem log_two_le_seven_tenths : Real.log 2 ≤ 7/10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (7:ℝ)/80 by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num) h 8
  rw [← Real.exp_nat_mul, show (8:ℕ) * ((7:ℝ)/80) = 7/10 by norm_num] at hp
  exact le_trans (by norm_num) hp

theorem base_constant {d L S : ℝ} (hd : 2 ≤ d) (hL : 0 ≤ L) (hS : 0 ≤ S) :
    Real.sqrt (6*d+25)/d + 2 * Real.sqrt (320 * Real.log 2 * L/d) +
      Real.sqrt (32 * Real.log 2 * S)/d ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  have hd' : 0 < d := by linarith
  have h₁ : Real.sqrt (6*d+25) / d ≤ 30 * (1/Real.sqrt d) := by
    have h : Real.sqrt (6*d+25) ≤ 30*Real.sqrt d := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hd'.le]; linarith⟩
    apply (div_le_div_of_nonneg_right h hd'.le).trans_eq
    field_simp
    nlinarith only [Real.sq_sqrt hd'.le]
  have h₂ : Real.sqrt (320 * Real.log 2 * L/d) ≤ 15 * Real.sqrt (L/d) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [log_two_le_seven_tenths]) (by positivity)
  have h₃ : Real.sqrt (32 * Real.log 2 * S)/d ≤ 30 * (Real.sqrt S/d) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hS]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith only [log_two_le_seven_tenths]) hS⟩
  linarith only [h₁,h₂,h₃]

def tagged {I T : Type} (π : I → ℝ) (p : I → T → ℝ) (w : I × T) : ℝ :=
  π w.1 * p w.1 w.2

theorem tagged_tv {I T : Type} [Fintype I] [Fintype T] {π : I → ℝ} (hπ : IsLaw π)
    (p q : I → T → ℝ) :
    tv (tagged π p) (tagged π q) = ∑ i, π i * tv (p i) (q i) :=
  tv_joint π hπ.nonneg p q

structure Transfer (X Z T : Type) [Fintype X] [Fintype Z] where
  left : Bool → X → ℝ
  right : Bool → Z → ℝ
  both : Z → ℝ
  proc : X → Z → T
  left_law : ∀ z, IsLaw (left z)
  right_law : ∀ b, IsLaw (right b)
  both_law : IsLaw both
  rect : Rectangular proc

namespace Transfer
variable {X Z T I : Type} [Fintype X] [Fintype Z] [Fintype T] [Fintype I]

def atSite (D : Transfer X Z T) (b z : Bool) := rectLaw (D.left z) (D.right b) D.proc

def middle (D : Transfer X Z T) := rectLaw (D.left false) D.both D.proc

end Transfer

open Matching

variable {d : Nat} {Θ X Z Y A : Type}
  [Fintype Θ] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A]

def switchChannel (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ)
    (P : Θ → X → Z → Y) (a : Θ → Y → X → A) (r : Trial Θ d) (b : Bool) : Y × A → ℝ :=
  let (t,i,j,m) := r
  rectLaw (leftPair (f t) m i j (true,true)) (rightPair (g t) m i j (b,b)) (addLeft (P t) (a t))

end
end Reach285
end

section

namespace Reach285.Reweight
noncomputable section
open OutputGap

section Coins
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def overwrite (s : Finset ι) (w : ι → Bool) : ι → Bool :=
  fun i => if i ∈ s then true else w i

def flipAt (i : ι) : Equiv.Perm (ι → Bool) where
  toFun w j := if j = i then !(w j) else w j
  invFun w j := if j = i then !(w j) else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h]

theorem force_one (i : ι) (f : (ι → Bool) → ℝ) :
    ∑ w, fair _ w * f (overwrite {i} w) =
      ∑ w, fair _ w * (if w i then 2*f w else 0) := by
  let p := fun w : ι → Bool => fair _ w * (if w i then 2*f w else 0)
  have he : ∑ w, (p w + p (flipAt i w)) = 2 * ∑ w, p w := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp, two_mul]
  have ha (w : ι → Bool) : p w + p (flipAt i w) = 2 * (fair _ w * f (overwrite {i} w)) := by
    cases h : w i
    · have hw : overwrite {i} w = flipAt i w := by
        funext j; by_cases hj : j = i <;> simp [overwrite,flipAt,hj,h]
      rw [hw]
      simp [p, flipAt, fair, h]
      ring_nf
    · have hw : overwrite {i} w = w := by
        funext j; by_cases hj : j = i <;> simp [overwrite,hj,h]
      simp [hw,p,flipAt,h]
      ring_nf
  simp only [ha, ← Finset.mul_sum] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he

theorem force_fair (s : Finset ι) (f : (ι → Bool) → ℝ) :
    ∑ w, fair _ w * f (overwrite s w) =
      ∑ w, fair _ w * ((2:ℝ)^s.card * marked s w * f w) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hw (w : ι → Bool) : overwrite ∅ w = w := by funext j; simp [overwrite]
    simp [hw,marked_is_indicator]
  | @insert i s hi ih =>
    have hw (w : ι → Bool) : overwrite (insert i s) w = overwrite {i} (overwrite s w) := by
      funext j; by_cases hj : j = i <;> simp [overwrite,hj]
    simp only [hw, Finset.card_insert_of_notMem hi, pow_succ]
    rw [ih (fun w => f (overwrite {i} w))]
    have hg (w : ι → Bool) : marked s (overwrite {i} w) = marked s w := by
      simp only [marked_is_indicator]
      have he : (∀ j ∈ s, overwrite {i} w j = true) ↔ ∀ j ∈ s, w j = true := by
        apply forall_congr'
        intro j
        by_cases hj : j = i <;> simp [overwrite,hj,hi]
      simp only [he]
    have h₁ := force_one i (fun w => (2:ℝ)^s.card * marked s w * f w)
    simp only [hg] at h₁
    rw [h₁]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases h : w i <;> simp [marked_is_indicator,h]
    ring_nf

end Coins

variable {d : Nat} {A Y : Type} [Fintype A] [DecidableEq Y]

theorem force_inactive (h : Site (d+1)) (k : Site d) (f : Draw d → ℝ) :
    ∑ w, fair _ w * f (overwrite (needed (inactive h k)) w) =
      ∑ w, fair _ w * (32 * inactiveEvent h k w * f w) := by
  simpa only [needed_card, inactiveEvent, show (2:ℝ)^5 = 32 by norm_num] using
    force_fair (needed (inactive h k)) f

end
end Reach285.Reweight
end

section

namespace Reach285
noncomputable section
open Reweight Matching Independent

def assemble {G : Nat} (m x : Config G) (b : MatrixIn G) : Coord G → Bool
  | .inl (i,false) => (m i).1
  | .inl (i,true) => (x i).1
  | .inr (.inl (j,false)) => (m j).2
  | .inr (.inl (j,true)) => (x j).2
  | .inr (.inr s) => b s

def splitDraw (G : Nat) : Config G × Config G × MatrixIn G ≃ (Coord G → Bool) where
  toFun r := assemble r.1 r.2.1 r.2.2
  invFun w := ((fun i => (w (.inl (i,false)), w (.inr (.inl (i,false))))),
    (fun i => (w (.inl (i,true)), w (.inr (.inl (i,true))))),
    fun s => w (.inr (.inr s)))
  left_inv r := by rfl
  right_inv w := by
    funext v
    rcases v with ⟨i,b⟩ | ⟨j,c⟩ | s
    · cases b <;> rfl
    · cases c <;> rfl
    · rfl

theorem matrixPrior_law (G : Nat) : IsLaw (matrixPrior G) :=
  ⟨prodMass_nonneg _ (fun _ => fairBit_law.nonneg),
    prodMass_sum _ (fun _ => fairBit_law.mass)⟩

theorem fair_assemble_mass {G : Nat} (m x : Config G) (b : MatrixIn G) :
    fair _ (assemble m x b) = prior G m * (prior G x * matrixPrior G b) := by
  simp only [fair, prior, matrixPrior, prodMass, TwoSite.unif, fairBit,
    Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

theorem fair_split {G : Nat} (f : (Coord G → Bool) → ℝ) :
    (∑ w, fair _ w * f w) =
    ∑ m, prior G m * (∑ x, prior G x *
      (∑ b, matrixPrior G b * f (assemble m x b))) := by
  rw [← Equiv.sum_comp (splitDraw G) (fun w => fair _ w * f w)]
  simp only [Fintype.sum_prod_type]
  change (∑ m, ∑ x, ∑ b, fair _ (assemble m x b) * f (assemble m x b)) = _
  simp only [fair_assemble_mass,
    Finset.mul_sum, mul_assoc]

def shrink {d : Nat} (h : Site (d+1)) (m : Config (d+1)) : Config d :=
  fun i => ((m (h.1.succAbove i)).1, (m (h.2.succAbove i)).2)

def extend {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) : Config (d+1) :=
  fun i => (Fin.insertNth (α := fun _ => Bool) h.1 u.1 (fun j => (m j).1) i,
            Fin.insertNth (α := fun _ => Bool) h.2 u.2 (fun j => (m j).2) i)

@[simp] theorem probe_extend {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) :
    probe h.1 h.2 (extend h u m) = u := by
  simp [probe,extend]

@[simp] theorem shrink_extend {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) :
    shrink h (extend h u m) = m := by
  funext j; simp [shrink,extend,Fin.insertNth_apply_succAbove]

theorem extend_shrink {d : Nat} (h : Site (d+1)) (m : Config (d+1)) :
    extend h (probe h.1 h.2 m) (shrink h m) = m := by
  funext i
  apply Prod.ext
  · by_cases he : i = h.1
    · simp [he,extend,probe]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [extend,shrink,Fin.insertNth_apply_succAbove]
  · by_cases he : i = h.2
    · simp [he,extend,probe]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [extend,shrink,Fin.insertNth_apply_succAbove]

def splitActive {d : Nat} (h : Site (d+1)) : TwoSite.Pair × Config d ≃ Config (d+1) where
  toFun r := extend h r.1 r.2
  invFun m := (probe h.1 h.2 m, shrink h m)
  left_inv r := Prod.ext (probe_extend h r.1 r.2) (shrink_extend h r.1 r.2)
  right_inv := extend_shrink h

theorem extend_mass {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) :
    prior (d+1) (extend h u m) = TwoSite.unif u * prior d m := by
  simp [prior, prodMass, TwoSite.unif, pow_succ, mul_comm]

theorem active_split {d : Nat} (h : Site (d+1)) (f : Config (d+1) → ℝ) :
    ∑ m, prior (d+1) m * f m =
      ∑ u, TwoSite.unif u * (∑ m, prior d m * f (extend h u m)) := by
  rw [← Equiv.sum_comp (splitActive h) (fun m => prior (d+1) m * f m)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  change (∑ u, ∑ m, prior (d+1) (extend h u m) * f (extend h u m)) = _
  simp only [extend_mass, mul_assoc]

theorem active_ignore {d : Nat} (h : Site (d+1)) (f : Config d → ℝ) :
    ∑ m, prior (d+1) m * f (shrink h m) = ∑ m, prior d m * f m := by
  rw [active_split h]
  simp only [shrink_extend, ← Finset.sum_mul, TwoSite.unif_law.mass, one_mul]

theorem extend_put {d : Nat} (h : Site (d+1)) (k : Site d) (u v : TwoSite.Pair) (m : Config d) :
    extend h u (put k.1 k.2 v m) = put (inactive h k).1 (inactive h k).2 v (extend h u m) := by
  funext i
  apply Prod.ext
  · by_cases hi : i = h.1
    · subst i
      simp [extend,put,inactive, Ne.symm (Fin.succAbove_ne _ _)]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [extend,put,inactive,Fin.insertNth_apply_succAbove]
  · by_cases hi : i = h.2
    · subst i
      simp [extend,put,inactive, Ne.symm (Fin.succAbove_ne _ _)]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [extend,put,inactive,Fin.insertNth_apply_succAbove]

end
end Reach285
end

section

namespace Reach285
noncomputable section
open Reweight Matching Independent OutputGap

def setEntry {G : Nat} (s : Site G) (z : Bool) (b : MatrixIn G) : MatrixIn G :=
  fun t => if t = s then z else b t

def exchangeEntry {G : Nat} (s : Site G) : Equiv.Perm (Bool × MatrixIn G) where
  toFun r := (r.2 s, setEntry s r.1 r.2)
  invFun r := (r.2 s, setEntry s r.1 r.2)
  left_inv r := by
    apply Prod.ext
    · simp [setEntry]
    · funext v; by_cases h : v = s <;> simp [setEntry,h]
  right_inv r := by
    apply Prod.ext
    · simp [setEntry]
    · funext v; by_cases h : v = s <;> simp [setEntry,h]

theorem resample_entry {G : Nat} (s : Site G) (f : MatrixIn G → ℝ) :
    ∑ z, fairBit z * (∑ b, matrixPrior G b * f (setEntry s z b)) =
      ∑ b, matrixPrior G b * f b := by
  have he := Equiv.sum_comp (exchangeEntry s)
    (fun r : Bool × MatrixIn G => fairBit r.1 * (matrixPrior G r.2 * f r.2))
  change (∑ r : Bool × MatrixIn G, fairBit r.1 * (matrixPrior G r.2 *
    f (setEntry s r.1 r.2))) = _ at he
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum] at he
  rw [he, ← Finset.sum_mul, fairBit_law.mass, one_mul]

theorem entry_overwrite {G : Nat} (s : Site G) (z : Bool) (f : MatrixIn G → ℝ) :
    ∑ b, matrixPrior G b * f (setEntry s z b) =
      ∑ b, matrixPrior G b * (if b s = z then 2 * f b else 0) := by
  have he := resample_entry s (fun b => if b s = z then f b else 0)
  have hh (v : Bool) (b : MatrixIn G) : setEntry s v b s = v := by simp [setEntry]
  simp only [hh, mul_ite_zero] at he
  have hsum (v : Bool) :
      (∑ b, if v = z then matrixPrior G b * f (setEntry s v b) else 0) =
      if v = z then ∑ b, matrixPrior G b * f (setEntry s v b) else 0 := by
    by_cases hv : v = z <;> simp [hv]
  simp only [hsum, mul_ite_zero, Fintype.sum_ite_eq'] at he
  have h2 : (∑ b, matrixPrior G b * (if b s = z then 2 * f b else 0)) =
      2 * ∑ b, matrixPrior G b * (if b s = z then f b else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split <;> ring
  rw [h2]
  
  simp only [fairBit] at he
  have he' : (1/2:ℝ) * (∑ b, matrixPrior G b * f (setEntry s z b)) =
      ∑ b, matrixPrior G b * (if b s = z then f b else 0) := by
    simpa only [mul_ite_zero] using he
  linarith

theorem entryChannel_overwrite {G : Nat} {Θ Y : Type} [Fintype Θ]
    (K : Θ → MatrixIn G → Y → ℝ) (u : Θ × Site G) (z : Bool) :
    entryChannel K u z = mixture (matrixPrior G) (fun b => K u.1 (setEntry u.2 z b)) := by
  funext y
  rw [entryChannel, coordLaw, marg, Finset.sum_filter, mixture, entry_overwrite u.2 z (fun b => K u.1 b y)]
  have hh : (∑ b, matrixPrior G b * (if b u.2 = z then 2 * K u.1 b y else 0)) =
      2 * ∑ b, if b u.2 = z then matrixPrior G b * K u.1 b y else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split <;> ring
  rw [hh]
  unfold matrixPrior fairBit
  ring

theorem matrix_probe_bound {d : Nat} {Θ Y : Type} [Fintype Θ] [Fintype Y]
    (h : Θ → Site (d+1)) {ν : Θ → ℝ} (hν : IsLaw ν)
    {K : Θ → MatrixIn (d+1) → Y → ℝ} (hK : ∀ t b, IsLaw (K t b)) :
    ∑ r, randomSite d ν r * infoBits fairBit
        (entryChannel K (r.1,inactive (h r.1) r.2)) ≤
      condInfoBits ν (fun _ => matrixPrior (d+1)) K / (d:ℝ)^2 := by
  rw [randomSite_average ν (fun t i => infoBits fairBit (entryChannel K (t,inactive (h t) i))),
    Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold condInfoBits
  simp only [← Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hν.nonneg t)
  have hi : Function.Injective (inactive (h t)) := by
    intro s₁ s₂ he
    exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst he))
      (Fin.succAbove_right_injective (congrArg Prod.snd he))
  let g := fun i : Site (d+1) => infoBits fairBit (entryChannel K (t,i))
  have hg i : 0 ≤ g i := fairBit_law.info_nonneg (entryChannel_law hK (t,i))
  calc
    _ = ∑ i ∈ Finset.univ.image (inactive (h t)), g i :=
      (Finset.sum_image (fun _ _ _ _ he => hi he)).symm
    _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)
    _ ≤ _ := sum_infoBits_le (A := fun _ : Site (d+1) => Bool) (fun _ => fairBit)
      (K t) (fun _ => fairBit_law.nonneg) (fun x => (hK t x).nonneg)

theorem matrix_probe_average {d : Nat} {Θ Y : Type} [Fintype Θ] [Fintype Y]
    (hd : 0 < d) (h : Θ → Site (d+1)) {ν : Θ → ℝ} {ρ : Θ × Site d → ℝ}
    (hν : IsLaw ν) (hρ : IsLaw ρ) (hdom : ∀ r, ρ r ≤ 16*randomSite d ν r)
    {K : Θ → MatrixIn (d+1) → Y → ℝ} (hK : ∀ t b, IsLaw (K t b))
    {S : ℝ} (hS : condInfoBits ν (fun _ => matrixPrior (d+1)) K ≤ S) :
    ∑ r, ρ r * tv (entryChannel K (r.1,inactive (h r.1) r.2) false)
      (entryChannel K (r.1,inactive (h r.1) r.2) true) ≤
      Real.sqrt (32 * Real.log 2 * S) / d := by
  have hs := (matrix_probe_bound h hν hK).trans (div_le_div_of_nonneg_right hS (sq_nonneg (d:ℝ)))
  have hc : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
  refine (average_cost (randomSite_law hd hν) hρ (by norm_num) hc hdom
    (fun r => fairBit_information _ (entryChannel_law hK (r.1,inactive (h r.1) r.2))) hs).trans_eq ?_
  rw [show 2 * Real.log 2 * (16 * (S / (d:ℝ)^2)) = 32 * Real.log 2 * S / (d:ℝ)^2 by ring,
    Real.sqrt_div' _ (sq_nonneg (d:ℝ)), Real.sqrt_sq (by positivity)]

end
end Reach285
end

section

namespace Reach285.ForceBits
noncomputable section
open Reweight Matching OutputGap

variable {d : Nat} {F Y : Type} [Fintype F] [Fintype Y]

abbrev Context (F : Type) (d : Nat) := F × Config d × Config d

def baseline (d : Nat) (ν : F → ℝ) (t : Context F d) : ℝ :=
  ν t.1 * (prior d t.2.1 * prior d t.2.2)

theorem baseline_law {ν : F → ℝ} (hν : IsLaw ν) (d : Nat) : IsLaw (baseline d ν) := by
  constructor
  · intro u
    exact mul_nonneg (hν.nonneg _) (mul_nonneg ((prior_law d).nonneg _) ((prior_law d).nonneg _))
  · simp only [baseline, Fintype.sum_prod_type, ← Finset.mul_sum, (prior_law d).mass,
      mul_one, hν.mass]

def selected (s : Site d) (x : Config d) : ℝ :=
  if probe s.1 s.2 x = (true,true) then 4 * prior d x else 0

theorem selected_average (s : Site d) (f : Config d → ℝ) :
    ∑ x, selected s x * f x = ∑ x, prior d x * f (put s.1 s.2 (true,true) x) := by
  have he := pairChannel_joint (fun x (_ : Unit) => f x) s.1 s.2 (true,true) ()
  simp only [TwoSite.unif, pairChannel, mixture, Finset.sum_filter, ← mul_ite_zero] at he
  simp only [selected, ite_mul, zero_mul, mul_assoc, ← mul_ite_zero, ← Finset.mul_sum]
  linarith only [he]

theorem selected_law (s : Site d) : IsLaw (selected s) := by
  constructor
  · intro x
    unfold selected
    split
    · exact mul_nonneg (by norm_num) ((prior_law d).nonneg _)
    · exact le_rfl
  · simpa only [mul_one, (prior_law d).mass] using selected_average s (fun _ => 1)

def forced (d : Nat) (ν : F → ℝ) (u : Context F d × Site d) : ℝ :=
  ν u.1.1 * (selected u.2 u.1.2.1 * selected u.2 u.1.2.2) / (d:ℝ)^2

omit [Fintype F] in
theorem forced_eq (ν : F → ℝ) (u : Context F d × Site d) :
    forced d ν u =
    if probe u.2.1 u.2.2 u.1.2.1 = (true,true) ∧ probe u.2.1 u.2.2 u.1.2.2 = (true,true)
    then 16 * randomSite d (baseline d ν) u else 0 := by
  unfold forced selected randomSite baseline
  by_cases hm : probe u.2.1 u.2.2 u.1.2.1 = (true,true) <;>
    by_cases hx : probe u.2.1 u.2.2 u.1.2.2 = (true,true) <;> simp [hm,hx]
  ring

theorem forced_le (hd : 0 < d) {ν : F → ℝ} (hν : IsLaw ν) (u : Context F d × Site d) :
    forced d ν u ≤ 16 * randomSite d (baseline d ν) u := by
  rw [forced_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) ((randomSite_law hd (baseline_law hν d)).nonneg _)

theorem forced_law (hd : 0 < d) {ν : F → ℝ} (hν : IsLaw ν) : IsLaw (forced d ν) := by
  constructor
  · intro u
    exact div_nonneg (mul_nonneg (hν.nonneg _) (mul_nonneg ((selected_law _).nonneg _)
      ((selected_law _).nonneg _))) (sq_nonneg _)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have he (s : Site d) : ∑ t, forced d ν (t,s) = 1 / (d:ℝ)^2 := by
      simp only [forced, Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.mul_sum,
        (selected_law s).mass, hν.mass, mul_one]
    simp only [he, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp

def overwrite (u : Context F d × Site d) : Context F d × Site d :=
  let p := put u.2.1 u.2.2 (true,true)
  ((u.1.1, p u.1.2.1, p u.1.2.2), u.2)

theorem forced_average (ν : F → ℝ) (f : Context F d × Site d → ℝ) :
    ∑ u, forced d ν u * f u =
    ∑ u, randomSite d (baseline d ν) u * f (overwrite u) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun u : Context F d × Site d =>
    randomSite d (baseline d ν) u * f (overwrite u)), Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [forced, randomSite, baseline, overwrite, Fintype.sum_prod_type,
    div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum, selected_average]

end
end Reach285.ForceBits
end

section

namespace Reach285
noncomputable section
open Reweight Matching

def visibleA {G : Nat} (h : Site G) (m x : Config G) : Config G :=
  put h.1 h.2 (true,true) (alice m x)

def visibleB {G : Nat} (h : Site G) (m x : Config G) : Config G :=
  put h.1 h.2 (true,true) (bob m x)

theorem put_extend_active {d : Nat} (h : Site (d+1)) (v u : TwoSite.Pair) (m : Config d) :
    put h.1 h.2 v (extend h u m) = extend h v m := by
  funext i
  apply Prod.ext
  · by_cases e : i = h.1
    · simp [put,extend,e]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    simp [put,extend,e,Fin.insertNth_apply_succAbove]
  · by_cases e : i = h.2
    · simp [put,extend,e]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    simp [put,extend,e,Fin.insertNth_apply_succAbove]

theorem visibleA_shrink {d : Nat} (h : Site (d+1)) (m x : Config (d+1)) :
    visibleA h m x = extend h (true,true) (alice (shrink h m) (shrink h x)) := by
  funext i
  apply Prod.ext
  · by_cases he : i = h.1
    · simp [visibleA,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleA,put,alice,shrink,extend,he,Fin.insertNth_apply_succAbove]
  · by_cases he : i = h.2
    · simp [visibleA,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleA,put,alice,shrink,extend,he,Fin.insertNth_apply_succAbove]

theorem visibleB_shrink {d : Nat} (h : Site (d+1)) (m x : Config (d+1)) :
    visibleB h m x = extend h (true,true) (bob (shrink h m) (shrink h x)) := by
  funext i
  apply Prod.ext
  · by_cases he : i = h.1
    · simp [visibleB,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleB,put,bob,shrink,extend,he,Fin.insertNth_apply_succAbove]
  · by_cases he : i = h.2
    · simp [visibleB,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleB,put,bob,shrink,extend,he,Fin.insertNth_apply_succAbove]

def matrixFlip {G : Nat} : Equiv.Perm (MatrixIn G) where
  toFun b s := !(b s)
  invFun b s := !(b s)
  left_inv b := by funext s; simp
  right_inv b := by funext s; simp

theorem fair_split_values {G : Nat} (f : (Coord G → Bool) → ℝ) :
    (∑ w, fair _ w * f w) =
    ∑ m, prior G m * (∑ x, prior G x *
      (∑ b, matrixPrior G b * f (assemble m x (matrixFlip b)))) := by
  rw [fair_split]
  refine Finset.sum_congr rfl fun m _ => congrArg (prior G m * ·) ?_
  refine Finset.sum_congr rfl fun x _ => congrArg (prior G x * ·) ?_
  exact (Equiv.sum_comp matrixFlip (fun b => matrixPrior G b * f (assemble m x b))).symm

def leftView {G : Nat} (a : Config G) (b : MatrixIn G) : FiveLayers.Left G :=
  ⟨fun i => (a i).1, fun j => (a j).2, b⟩

def rightView {G : Nat} (a : Config G) : FiveLayers.Right G :=
  ⟨fun i => (a i).1, fun j => (a j).2⟩

theorem five_left_eq {G : Nat} (h : Site G) (m x : Config G) (b : MatrixIn G) (z : Bool) :
    FiveLayers.left h z (assemble m x (matrixFlip b)) =
      leftView (visibleA h m x) (setEntry h z b) := by
  change FiveLayers.Left.mk _ _ _ = FiveLayers.Left.mk _ _ _
  rw [FiveLayers.Left.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · funext i
    by_cases he : i = h.1
    · simp [pairBits,visibleA,put,he]
    cases hm : (m i).1 <;> cases hx : (x i).1 <;>
      simp [pairBits,assemble,visibleA,put,alice,he,hm,hx]
  · funext i
    by_cases he : i = h.2
    · simp [pairBits,visibleA,put,he]
    cases hm : (m i).2 <;> cases hx : (x i).2 <;>
      simp [pairBits,assemble,visibleA,put,alice,he,hm,hx]
  · funext s
    by_cases he : s = h <;> simp [matrixBit,assemble,matrixFlip,setEntry,he]

theorem five_right_eq {G : Nat} (h : Site G) (m x : Config G) (b : MatrixIn G) :
    FiveLayers.right h (assemble m x (matrixFlip b)) = rightView (visibleB h m x) := by
  change FiveLayers.Right.mk _ _ = FiveLayers.Right.mk _ _
  rw [FiveLayers.Right.mk.injEq]
  refine ⟨?_,?_⟩
  · funext i
    by_cases he : i = h.1
    · simp [pairBits,visibleB,put,he]
    cases hm : (m i).1 <;> cases hx : (x i).1 <;>
      simp [pairBits,assemble,visibleB,put,bob,he,hm,hx]
  · funext i
    by_cases he : i = h.2
    · simp [pairBits,visibleB,put,he]
    cases hm : (m i).2 <;> cases hx : (x i).2 <;>
      simp [pairBits,assemble,visibleB,put,bob,he,hm,hx]

theorem overwrite_assemble {G : Nat} (y : Site G) (m x : Config G) (b : MatrixIn G) :
    Reweight.overwrite (needed y) (assemble m x (matrixFlip b)) =
      assemble (put y.1 y.2 (true,true) m) (put y.1 y.2 (true,true) x)
        (matrixFlip (setEntry y false b)) := by
  funext v
  rcases v with ⟨i,c⟩ | ⟨j,c⟩ | s
  · cases c <;> by_cases he : i = y.1 <;> simp [Reweight.overwrite,needed,assemble,put,he]
  · cases c <;> by_cases he : j = y.2 <;> simp [Reweight.overwrite,needed,assemble,put,he]
  · by_cases he : s = y <;> simp [Reweight.overwrite,needed,assemble,matrixFlip,setEntry,he]

end
end Reach285
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap

variable {d : Nat} {R X Z Y A B : Type}
  [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]

structure Proc (d : Nat) (R X Z Y A B : Type) [Fintype X] [Fintype Z] where
  f : R → Config (d+1) → MatrixIn (d+1) → X → ℝ
  g : R → Config (d+1) → Z → ℝ
  pre : R → X → Z → Y
  sendA : R → Y → X → A
  sendB : R → Y → Z → B
  f_law : ∀ r a m, IsLaw (f r a m)
  g_law : ∀ r b, IsLaw (g r b)
  rectangle : ∀ r, Rectangular (pre r)

abbrev Ctx (R : Type) (d : Nat) := R × Site (d+1)
abbrev MatrixCtx (R : Type) (d : Nat) := Ctx R d × MatrixIn (d+1)

namespace Proc
variable (π : Proc d R X Z Y A B)

def transcript (r : R) := addLeft (π.pre r) (π.sendA r)
def full (r : R) := addRight (π.transcript r) (fun t => π.sendB r t.1)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem transcript_rect (r : R) : Rectangular (π.transcript r) :=
  (π.rectangle r).addLeft (π.sendA r)

def inputA (t : MatrixCtx R d) (a : Config d) : X → ℝ :=
  π.f t.1.1 (extend t.1.2 (true,true) a) (setEntry t.1.2 false t.2)

def inputB (t : MatrixCtx R d) (b : Config d) : Z → ℝ :=
  π.g t.1.1 (extend t.1.2 (true,true) b)

def pairRaw (t : Ctx R d) (m x : Config d) (b : MatrixIn (d+1)) (z : Bool) :
    Config (d+1) × MatrixIn (d+1) × Config (d+1) :=
  (extend t.2 (true,true) (alice m x),setEntry t.2 z b,extend t.2 (true,true) (bob m x))

def rawPrior (d : Nat) (w : MatrixIn (d+1) × Config d) : ℝ :=
  matrixPrior (d+1) w.1 * prior d w.2

theorem rawPrior_law (d : Nat) : IsLaw (rawPrior d) := by
  constructor
  · intro w
    exact mul_nonneg ((matrixPrior_law _).nonneg _) ((prior_law _).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [rawPrior, ← Finset.mul_sum, (prior_law d).mass, mul_one, (matrixPrior_law _).mass]

abbrev Raw (d : Nat) := Config (d+1) × MatrixIn (d+1) × Config (d+1)

def rawLaw (t : Ctx R d) (m : Config d) (z : Bool) : Raw d → ℝ :=
  push (fun w : MatrixIn (d+1) × Config d => pairRaw t m w.2 w.1 z) (rawPrior d)

def rawRun {T : Type} (P : R → X → Z → T) (r : R) (w : Raw d) : T → ℝ :=
  rectLaw (π.f r w.1 w.2.1) (π.g r w.2.2) (P r)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem rawRun_law {T : Type} [Fintype T] (P : R → X → Z → T) (r : R) (w : Raw d) :
    IsLaw (π.rawRun P r w) := (π.f_law ..).rect (π.g_law ..) _

variable [Fintype R]

def ctxLaw (ν : R → ℝ) (t : Ctx R d) : ℝ := ν t.1 * FiveLayers.location d t.2

theorem ctxLaw_law {ν : R → ℝ} (hν : IsLaw ν) : IsLaw (ctxLaw (d := d) ν) := by
  constructor
  · intro t; exact mul_nonneg (hν.nonneg _) ((FiveLayers.location_law d).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [ctxLaw, ← Finset.mul_sum, (FiveLayers.location_law d).mass, mul_one, hν.mass]

def matrixCtxLaw (ν : R → ℝ) (t : MatrixCtx R d) : ℝ :=
  ctxLaw ν t.1 * matrixPrior (d+1) t.2

theorem matrixCtxLaw_law {ν : R → ℝ} (hν : IsLaw ν) : IsLaw (matrixCtxLaw (d := d) ν) := by
  constructor
  · intro t
    exact mul_nonneg ((ctxLaw_law hν).nonneg _) ((matrixPrior_law _).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [matrixCtxLaw, ← Finset.mul_sum, (matrixPrior_law _).mass, mul_one,
      (ctxLaw_law hν).mass]

def budget {T : Type} [Fintype T] (ν : R → ℝ) (P : R → X → Z → T) : ℝ :=
  ∑ t : Ctx R d, ctxLaw ν t * (∑ m, prior d m *
    infoBits (rawLaw t m false) (π.rawRun P t.1))

def prefixAt (t : MatrixCtx R d) (m x : Config d) : Y → ℝ :=
  experiment (π.inputA t) (π.inputB t) (π.pre t.1.1) m x

omit [Fintype A] [Fintype B] in
theorem prefix_budget (ν : R → ℝ) (hν : IsLaw ν) :
    ∑ t : MatrixCtx R d, matrixCtxLaw ν t *
      condInfoBits (prior d) (fun _ => prior d) (π.prefixAt t) ≤
        π.budget ν π.pre := by
  exact condition_matrix_raw (ctxLaw_law hν) (fun _ => matrixPrior_law _)
    (fun t m bx => pairRaw t m bx.2 bx.1 false) (fun t _ => π.rawRun π.pre t.1)
    (fun t _ u => π.rawRun_law π.pre t.1 u)

def matrixRun (t : ForceBits.Context (Ctx R d) d) (b : MatrixIn (d+1)) : Y × A → ℝ :=
  π.rawRun π.transcript t.1.1 (pairRaw t.1 t.2.1 t.2.2 b false)

omit [Fintype B] [Fintype R] in
theorem matrixRun_law (t : ForceBits.Context (Ctx R d) d) (b : MatrixIn (d+1)) :
    IsLaw (π.matrixRun t b) := π.rawRun_law _ _ _

omit [Fintype B] in

theorem matrix_budget (ν : R → ℝ) (hν : IsLaw ν) :
    condInfoBits (ForceBits.baseline d (ctxLaw ν)) (fun _ => matrixPrior (d+1))
      π.matrixRun ≤ π.budget ν π.transcript := by
  unfold condInfoBits budget
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [ForceBits.baseline, Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((ctxLaw_law hν).nonneg t)
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ((prior_law d).nonneg m)
  rw [rawLaw, infoBits_push]
  let K := fun (x : Config d) (b : MatrixIn (d+1)) =>
    π.rawRun π.transcript t.1 (pairRaw t m x b false)
  have hi := condInfoBits_le_joint (prior d) (fun _ => matrixPrior (d+1)) K
    (prior_law d).nonneg (prior_law d).mass (fun _ => (matrixPrior_law _).nonneg)
    (fun _ => (matrixPrior_law _).mass) (fun _ _ => (π.rawRun_law ..).nonneg)
    (fun _ _ => (π.rawRun_law ..).mass)
  
  have hs : infoBits (fun r : Config d × MatrixIn (d+1) => prior d r.1 * matrixPrior (d+1) r.2)
      (fun r => K r.1 r.2) =
      infoBits (rawPrior d) (fun w => K w.2 w.1) := by
    have hm : mixture (fun r : Config d × MatrixIn (d+1) => prior d r.1 * matrixPrior (d+1) r.2)
        (fun r => K r.1 r.2) = mixture (rawPrior d) (fun w => K w.2 w.1) := by
      funext y
      exact (Equiv.sum_comp (Equiv.prodComm (MatrixIn (d+1)) (Config d))
        (fun r => prior d r.1 * matrixPrior (d+1) r.2 * K r.1 r.2 y)).symm.trans
          (Finset.sum_congr rfl fun w _ => by simp only [rawPrior, Equiv.prodComm_apply, Prod.swap]; rw [mul_comm (prior d w.2)])
    rw [infoBits, infoBits, hm]
    exact (Equiv.sum_comp (Equiv.prodComm (MatrixIn (d+1)) (Config d))
      (fun r => prior d r.1 * matrixPrior (d+1) r.2 * klBits (K r.1 r.2)
        (mixture (rawPrior d) (fun w => K w.2 w.1)))).symm.trans
          (Finset.sum_congr rfl fun w _ => by simp only [rawPrior, Equiv.prodComm_apply, Prod.swap]; rw [mul_comm (prior d w.2)])
  exact hi.trans_eq hs

end Proc

end
end Reach285.Base
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc

variable {d : Nat} {R X Z Y A B : Type}
  [Fintype R] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]

def forceMatrixContext (u : Trial (MatrixCtx R d) d) : Trial (MatrixCtx R d) d :=
  ((u.1.1, setEntry (inactive u.1.1.2 (u.2.1,u.2.2.1)) false u.1.2),u.2)

def forceMatrixLaw (ν : R → ℝ) (u : Trial (MatrixCtx R d) d) : ℝ :=
  trialLaw d (matrixCtxLaw ν) u *
    (if u.1.2 (inactive u.1.1.2 (u.2.1,u.2.2.1)) = false then 2 else 0)

def matrixLast (R : Type) (d : Nat) :
    Trial (Ctx R d) d × MatrixIn (d+1) ≃ Trial (MatrixCtx R d) d where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun w := ((w.1.1,w.2),w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem forceMatrix_expect (ν : R → ℝ) (f : Trial (MatrixCtx R d) d → ℝ) :
    ∑ u, forceMatrixLaw ν u * f u =
      ∑ u, trialLaw d (matrixCtxLaw ν) u * f (forceMatrixContext u) := by
  rw [← Equiv.sum_comp (matrixLast R d) (fun u => forceMatrixLaw ν u * f u),
    ← Equiv.sum_comp (matrixLast R d) (fun u =>
      trialLaw d (matrixCtxLaw ν) u * f (forceMatrixContext u))]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := congrArg (fun v => trialLaw d (ctxLaw ν) t * v)
    (entry_overwrite (inactive t.1.2 (t.2.1,t.2.2.1)) false (fun b => f ((t.1,b),t.2)))
  simp only [Finset.mul_sum] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    change forceMatrixLaw ν ((t.1,b),t.2) * f ((t.1,b),t.2) = _
    simp only [forceMatrixLaw, trialLaw, matrixCtxLaw]
    by_cases e : b (inactive t.1.2 (t.2.1,t.2.2.1)) = false <;> simp [e]
    all_goals ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    change _ = trialLaw d (matrixCtxLaw ν) ((t.1,b),t.2) * f (forceMatrixContext ((t.1,b),t.2))
    simp only [trialLaw, matrixCtxLaw, forceMatrixContext]
    ring

theorem forceMatrix_law (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (forceMatrixLaw (d := d) ν) := by
  constructor
  · intro u
    exact mul_nonneg ((trialLaw_isLaw hd (matrixCtxLaw_law hν)).nonneg u)
      (by split <;> norm_num)
  · have he := forceMatrix_expect (d := d) ν (fun _ => 1)
    simpa only [mul_one, (trialLaw_isLaw hd (matrixCtxLaw_law hν)).mass] using he

theorem forceMatrix_dom (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) (u : Trial (MatrixCtx R d) d) :
    forceMatrixLaw ν u ≤ 2 * trialLaw d (matrixCtxLaw ν) u := by
  have hp := (trialLaw_isLaw hd (matrixCtxLaw_law hν)).nonneg u
  unfold forceMatrixLaw
  split <;> linarith

namespace Proc
variable (π : Proc d R X Z Y A B)

omit [Fintype B] in

theorem switch_budget_bound (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) {L : ℝ}
    (hL : π.budget ν π.pre ≤ L) :
    ∑ u, trialLaw d (matrixCtxLaw ν) u *
      switchGap π.inputA π.inputB (fun t => π.pre t.1.1)
        (fun t => π.sendA t.1.1) (forceMatrixContext u) ≤
        Real.sqrt (320 * Real.log 2 * L / d) := by
  rw [← forceMatrix_expect]
  exact average_switch_gap hd (matrixCtxLaw_law hν) (forceMatrix_law hd hν) (forceMatrix_dom hd hν)
    (fun _ _ => π.f_law ..) (fun _ _ => π.g_law ..)
    (fun t => π.rectangle t.1.1) (fun t => π.sendA t.1.1)
    ((π.prefix_budget ν hν).trans hL)

omit [Fintype B] in

theorem read_budget_bound (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) {S : ℝ}
    (hS : π.budget ν π.transcript ≤ S) :
    ∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u *
      tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
        (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true) ≤
          Real.sqrt (32 * Real.log 2 * S)/d := by
  have he := ForceBits.forced_average (ctxLaw (d := d) ν) (fun u =>
    tv (entryChannel π.matrixRun (u.1,inactive u.1.1.2 u.2) false)
       (entryChannel π.matrixRun (u.1,inactive u.1.1.2 u.2) true))
  change (∑ u, ForceBits.forced d (ctxLaw ν) u * _) = _ at he
  rw [show (∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u *
      tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
        (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true)) = _ from he.symm]
  have hm : condInfoBits (ForceBits.baseline d (ctxLaw ν)) (fun _ => matrixPrior (d+1))
      π.matrixRun ≤ S := (π.matrix_budget ν hν).trans hS
  have hh := matrix_probe_average (d := d) (Θ := ForceBits.Context (Ctx R d) d)
    (Y := Y × A) (K := π.matrixRun) (ν := ForceBits.baseline d (ctxLaw ν))
    (ρ := ForceBits.forced d (ctxLaw ν)) (S := S) hd (fun t => t.1.2)
    (ForceBits.baseline_law (ctxLaw_law hν) d)
    (ForceBits.forced_law hd (ctxLaw_law hν))
    (fun r => ForceBits.forced_le hd (ctxLaw_law hν) r) (fun t b => π.matrixRun_law t b) hm
  exact hh

end Proc
end
end Reach285.Base
end

section

namespace Reach285
noncomputable section
open Matching OutputGap

variable {d : Nat} {X Z T M : Type} [Fintype X] [Fintype Z] [Fintype M]
variable {P : X → Z → T}

theorem marked_rect_mixture (m : Config d) (f : Config d → X → ℝ)
    (g : Config d → Z → ℝ) (hP : Rectangular P) :
    mixture (prior d) (fun x => rectLaw (f (alice m x)) (g (bob m x)) P) =
      rectLaw (mixture (prior d) (fun x => f (alice m x)))
              (mixture (prior d) (fun x => g (bob m x))) P := by
  funext t
  simp only [mixture, rectLaw_factor hP]
  rw [massOn_mixture, massOn_mixture]
  exact marked_independent m (fun u => massOn (f u) (leftOK P t))
    (fun u => massOn (g u) (rightOK P t))

theorem massOn_mix {μ : M → ℝ} (f : M → X → ℝ) (E : X → Prop) :
    massOn (mixture μ f) E = ∑ b, μ b * massOn (f b) E := by
  classical
  unfold massOn mixture
  have he (x : X) : (if E x then ∑ b, μ b * f b x else 0) =
      ∑ b, μ b * (if E x then f b x else 0) := by
    by_cases hx : E x <;> simp [hx]
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem rectLaw_mix_left {μ : M → ℝ} (f : M → X → ℝ) (ν : Z → ℝ)
    (hP : Rectangular P) :
    rectLaw (mixture μ f) ν P = mixture μ (fun b => rectLaw (f b) ν P) := by
  funext t
  rw [rectLaw_factor hP, massOn_mix, Finset.sum_mul]
  simp only [mixture, rectLaw_factor hP, mul_assoc]

def pin {G : Nat} (h y : Reweight.Site G) (a b : TwoSite.Pair) (x : Config G) : Config G :=
  put y.1 y.2 b (put h.1 h.2 a x)

theorem pin_comm {G : Nat} {h y : Reweight.Site G}
    (hr : h.1 ≠ y.1) (hc : h.2 ≠ y.2) (a b : TwoSite.Pair) (x : Config G) :
    pin h y a b x = pin y h b a x := by
  funext i
  apply Prod.ext
  · by_cases h₁ : i = h.1 <;> by_cases h₂ : i = y.1
    · exact (hr (h₁.symm.trans h₂)).elim
    · simp [pin,put,h₁,hr]
    · simp [pin,put,h₂,Ne.symm hr]
    · simp [pin,put,h₁,h₂]
  · by_cases h₁ : i = h.2 <;> by_cases h₂ : i = y.2
    · exact (hc (h₁.symm.trans h₂)).elim
    · simp [pin,put,h₁,hc]
    · simp [pin,put,h₂,Ne.symm hc]
    · simp [pin,put,h₁,h₂]

theorem pin_shrink {d : Nat} (h : Reweight.Site (d+1)) (k : Reweight.Site d)
    (a b : TwoSite.Pair) (m : Config (d+1)) :
    pin h (Reweight.inactive h k) a b m = extend h a (put k.1 k.2 b (shrink h m)) := by
  rw [extend_put]
  unfold pin
  have hm := extend_shrink h m
  conv_lhs => rw [← hm]
  rw [put_extend_active]

theorem setEntry_comm {G : Nat} {h y : Reweight.Site G} (hxy : h ≠ y)
    (a b : Bool) (x : MatrixIn G) :
    setEntry h a (setEntry y b x) = setEntry y b (setEntry h a x) := by
  funext i
  by_cases hi : i = h <;> by_cases hj : i = y
  · exact (hxy (hi.symm.trans hj)).elim
  · simp [setEntry,hi,hxy]
  · simp [setEntry,hj,Ne.symm hxy]
  · simp [setEntry,hi,hj]

end
end Reach285
end

section

namespace Reach285.Reweight
noncomputable section
open Matching

variable {d : Nat}

def reverseIndex (h : Site (d+1)) (k : Site d) : Site d :=
  (k.1.predAbove h.1, k.2.predAbove h.2)

theorem inactive_reverseIndex (h : Site (d+1)) (k : Site d) :
    inactive (inactive h k) (reverseIndex h k) = h :=
  Prod.ext (Fin.succAbove_succAbove_predAbove ..) (Fin.succAbove_succAbove_predAbove ..)

theorem reverseIndex_twice (h : Site (d+1)) (k : Site d) :
    reverseIndex (inactive h k) (reverseIndex h k) = k :=
  Prod.ext (Fin.predAbove_predAbove_succAbove ..) (Fin.predAbove_predAbove_succAbove ..)

variable {Θ : Type} [Fintype Θ]

end
end Reach285.Reweight
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap

variable {d : Nat} {R X Z Y A B : Type}
  [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]

abbrev Label (R : Type) (d : Nat) := Ctx R d × Site d × Config (d+1)

namespace Proc
variable (π : Proc d R X Z Y A B)

def leftFix (t : Label R d) (z : Bool) (b : MatrixIn (d+1)) : X → ℝ :=
  mixture (prior (d+1)) (fun x => π.f t.1.1
    (pin t.1.2 (inactive t.1.2 t.2.1) (true,true) (true,true) (alice t.2.2 x))
    (setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b)))

def rightFix (t : Label R d) (u v : Bool) : Z → ℝ :=
  mixture (prior (d+1)) (fun x => π.g t.1.1
    (pin t.1.2 (inactive t.1.2 t.2.1) (u,u) (v,v) (bob t.2.2 x)))

def pinned (t : Label R d) (z u v : Bool) (b : MatrixIn (d+1)) : Y × A → ℝ :=
  rectLaw (π.leftFix t z b) (π.rightFix t u v) (π.transcript t.1.1)

def transfer (t : Label R d) : Transfer X Z (Y × A) where
  left z := mixture (matrixPrior (d+1)) (π.leftFix t z)
  right b := if b then π.rightFix t false true else π.rightFix t true false
  both := π.rightFix t true true
  proc := π.transcript t.1.1
  left_law z := (matrixPrior_law _).mix (fun _ => (prior_law _).mix (fun _ => π.f_law ..))
  right_law b := by cases b <;> exact (prior_law _).mix (fun _ => π.g_law ..)
  both_law := (prior_law _).mix (fun _ => π.g_law ..)
  rect := π.transcript_rect _

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem atSite_eq (t : Label R d) (b z : Bool) :
    (π.transfer t).atSite b z = mixture (matrixPrior (d+1)) (fun m => π.pinned t z (!b) b m) := by
  cases b <;>
    exact rectLaw_mix_left _ _ (π.transcript_rect _)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem middle_eq (t : Label R d) :
    (π.transfer t).middle = mixture (matrixPrior (d+1)) (fun m => π.pinned t false true true m) :=
  rectLaw_mix_left _ _ (π.transcript_rect _)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem leftFix_eq (t : Label R d) (b : MatrixIn (d+1)) :
    π.leftFix t false b =
      leftPair (π.inputA (t.1, setEntry (inactive t.1.2 t.2.1) false b))
        (shrink t.1.2 t.2.2) t.2.1.1 t.2.1.2 (true,true) := by
  funext y
  simp only [leftFix, leftPair, mixture, inputA, pin_shrink]
  exact active_ignore t.1.2 (fun x => π.f t.1.1
    (extend t.1.2 (true,true) (put t.2.1.1 t.2.1.2 (true,true) (alice (shrink t.1.2 t.2.2) x)))
    (setEntry t.1.2 false (setEntry (inactive t.1.2 t.2.1) false b)) y)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem rightFix_eq (t : Label R d) (v : Bool) :
    π.rightFix t true v =
      rightPair (π.inputB (t.1, fun _ => false)) (shrink t.1.2 t.2.2)
        t.2.1.1 t.2.1.2 (v,v) := by
  funext y
  simp only [rightFix, rightPair, mixture, inputB, pin_shrink]
  exact active_ignore t.1.2 (fun x => π.g t.1.1
    (extend t.1.2 (true,true) (put t.2.1.1 t.2.1.2 (v,v) (bob (shrink t.1.2 t.2.2) x))) y)

def switchTrial (t : Label R d) (b : MatrixIn (d+1)) : Trial (MatrixCtx R d) d :=
  ((t.1,b),t.2.1.1,t.2.1.2,shrink t.1.2 t.2.2)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem pinned_switch (t : Label R d) (b : MatrixIn (d+1)) (v : Bool) :
    π.pinned t false true v b =
    switchChannel π.inputA π.inputB (fun t => π.pre t.1.1) (fun t => π.sendA t.1.1)
      (forceMatrixContext (switchTrial t b)) v := by
  rw [pinned, π.leftFix_eq, π.rightFix_eq]
  rfl

def swapLabel (t : Label R d) : Label R d :=
  ((t.1.1,inactive t.1.2 t.2.1),reverseIndex t.1.2 t.2.1,t.2.2)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem pinned_swap (t : Label R d) (b : MatrixIn (d+1)) (u v : Bool) :
    π.pinned t false u v b = π.pinned (swapLabel t) false v u b := by
  have hr := (inactive_ne t.1.2 t.2.1).1
  have hc := (inactive_ne t.1.2 t.2.1).2
  have he : t.1.2 ≠ inactive t.1.2 t.2.1 := fun h => hr (congrArg Prod.fst h.symm)
  unfold pinned leftFix rightFix
  simp only [swapLabel,inactive_reverseIndex]
  simp only [pin_comm (Ne.symm hr) (Ne.symm hc), setEntry_comm he]

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem pinned_mixture (t : Label R d) (z u v : Bool) (b : MatrixIn (d+1)) :
    π.pinned t z u v b = mixture (prior (d+1)) (fun x => π.rawRun π.transcript t.1.1
      (pin t.1.2 (inactive t.1.2 t.2.1) (true,true) (true,true) (alice t.2.2 x),
       setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b),
       pin t.1.2 (inactive t.1.2 t.2.1) (u,u) (v,v) (bob t.2.2 x))) := by
  exact (marked_rect_mixture t.2.2
    (fun x => π.f t.1.1 (pin t.1.2 (inactive t.1.2 t.2.1) (true,true) (true,true) x)
      (setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b)))
    (fun x => π.g t.1.1 (pin t.1.2 (inactive t.1.2 t.2.1) (u,u) (v,v) x))
    (π.transcript_rect t.1.1)).symm

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem forced_original (t : Label R d) (z : Bool) :
    (π.transfer t).atSite false z =
    mixture (matrixPrior (d+1)) (fun b => mixture (prior (d+1)) (fun x =>
      π.rawRun π.transcript t.1.1
        (visibleA t.1.2 (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) t.2.2)
          (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) x),
         setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b),
         visibleB t.1.2 (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) t.2.2)
          (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) x)))) := by
  rw [π.atSite_eq]
  apply congrArg (mixture (matrixPrior (d+1)))
  funext b
  rw [π.pinned_mixture]
  apply congrArg (mixture (prior (d+1)))
  funext x
  apply congrArg (π.rawRun π.transcript t.1.1)
  have hr := (inactive_ne t.1.2 t.2.1).1
  have hc := (inactive_ne t.1.2 t.2.1).2
  simp only [Bool.not_false, visibleA, visibleB, alice_put, bob_put, Bool.true_and, Bool.not_true, Bool.false_and]
  rw [pin_comm (Ne.symm hr) (Ne.symm hc) (true,true) (true,true),
    pin_comm (Ne.symm hr) (Ne.symm hc) (true,true) (false,false)]
  rfl

def readTrial (t : Label R d) (x : Config (d+1)) :
    ForceBits.Context (Ctx R d) d × Site d :=
  (((t.1.1,inactive t.1.2 t.2.1),shrink (inactive t.1.2 t.2.1) t.2.2,
    shrink (inactive t.1.2 t.2.1) x),reverseIndex t.1.2 t.2.1)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem atSite_read [Fintype R] (t : Label R d) (z : Bool) :
    (π.transfer t).atSite true z =
      mixture (prior (d+1)) (fun x => entryChannel π.matrixRun
        ((ForceBits.overwrite (readTrial t x)).1,t.1.2) z) := by
  rw [π.atSite_eq]
  have hm (x : Config (d+1)) : entryChannel π.matrixRun
      ((ForceBits.overwrite (readTrial t x)).1,t.1.2) z =
      mixture (matrixPrior (d+1)) (fun b =>
        π.matrixRun (ForceBits.overwrite (readTrial t x)).1 (setEntry t.1.2 z b)) :=
    entryChannel_overwrite π.matrixRun _ z
  simp only [hm]
  rw [mixture_swap]
  apply congrArg (mixture (matrixPrior (d+1)))
  funext b
  rw [π.pinned_mixture]
  apply congrArg (mixture (prior (d+1)))
  funext x
  have hr := (inactive_ne t.1.2 t.2.1).1
  have hc := (inactive_ne t.1.2 t.2.1).2
  have he : t.1.2 ≠ inactive t.1.2 t.2.1 := fun h => hr (congrArg Prod.fst h.symm)
  simp only [Bool.not_true, readTrial, ForceBits.overwrite, matrixRun, pairRaw]
  apply congrArg (π.rawRun π.transcript t.1.1)
  rw [setEntry_comm he, pin_comm (Ne.symm hr) (Ne.symm hc) (true,true) (true,true),
    pin_comm (Ne.symm hr) (Ne.symm hc) (false,false) (true,true)]
  
  have hA := pin_shrink (inactive t.1.2 t.2.1) (reverseIndex t.1.2 t.2.1)
    (true,true) (true,true) (alice t.2.2 x)
  have hB := pin_shrink (inactive t.1.2 t.2.1) (reverseIndex t.1.2 t.2.1)
    (true,true) (false,false) (bob t.2.2 x)
  rw [inactive_reverseIndex] at hA hB
  rw [hA,hB,alice_put,bob_put]
  rfl

def switchExpectation (t : Label R d) : ℝ :=
  ∑ b, matrixPrior (d+1) b *
    switchGap π.inputA π.inputB (fun t => π.pre t.1.1) (fun t => π.sendA t.1.1)
      (forceMatrixContext (switchTrial t b))

omit [Fintype B] in
theorem first_switch (t : Label R d) :
    tv ((π.transfer t).atSite false false) ((π.transfer t).middle) ≤
      π.switchExpectation t := by
  rw [π.atSite_eq, π.middle_eq]
  refine (tv_mix_le (matrixPrior_law _) _ _).trans_eq ?_
  unfold switchExpectation
  refine Finset.sum_congr rfl fun b _ => congrArg (matrixPrior (d+1) b * ·) ?_
  simp only [Bool.not_false, π.pinned_switch]
  rfl

omit [Fintype B] in
theorem second_switch (t : Label R d) :
    tv ((π.transfer t).atSite true false) ((π.transfer t).middle) ≤
      π.switchExpectation (swapLabel t) := by
  have ha : (π.transfer t).atSite true false = (π.transfer (swapLabel t)).atSite false false := by
    rw [π.atSite_eq, π.atSite_eq]
    simp only [Bool.not_true,Bool.not_false,π.pinned_swap t]
  have hb : (π.transfer t).middle = (π.transfer (swapLabel t)).middle := by
    rw [π.middle_eq,π.middle_eq]
    simp only [π.pinned_swap t]
  rw [ha,hb]
  exact π.first_switch _

def readExpectation (t : Label R d) : ℝ :=
  ∑ x : Config (d+1), prior (d+1) x *
    tv (entryChannel π.matrixRun ((ForceBits.overwrite (readTrial t x)).1,t.1.2) false)
       (entryChannel π.matrixRun ((ForceBits.overwrite (readTrial t x)).1,t.1.2) true)

omit [Fintype B] in
theorem transfer_local_bound [Fintype R] (t : Label R d) :
    tv ((π.transfer t).atSite false false) ((π.transfer t).atSite false true) ≤
      π.switchExpectation t + π.switchExpectation (swapLabel t) + π.readExpectation t := by
  have hm := move_via_both (νboth := (π.transfer t).both) (π.transfer t).left_law
    ((π.transfer t).right_law false) ((π.transfer t).right_law true) (π.transfer t).rect
  have hr : tv ((π.transfer t).atSite true false) ((π.transfer t).atSite true true) ≤ π.readExpectation t := by
    rw [π.atSite_read,π.atSite_read]
    exact tv_mix_le (prior_law _) _ _
  exact hm.trans (add_le_add (add_le_add (π.first_switch t) (π.second_switch t)) hr)

end Proc
end
end Reach285.Base
end

section

namespace Reach285
noncomputable section
open Reweight Matching OutputGap

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

theorem klBits_push_le [DecidableEq V] (f : U → V) {p q : U → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u) (hs : ∀ u, 0 < p u → 0 < q u) :
    klBits (push f p) (push f q) ≤ klBits p q := by
  unfold klBits
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [← Finset.sum_fiberwise Finset.univ f (fun u => p u * Real.log (p u / q u))]
  apply Finset.sum_le_sum
  intro v _
  exact log_sum_ineq (Finset.univ.filter (fun u => f u = v)) p q
    (fun u _ => hp u) (fun u _ => hq u) (fun u _ => hs u)

omit [Fintype W] in
theorem push_mixture [DecidableEq W] (f : U → W) (μ : V → ℝ) (K : V → U → ℝ) :
    push f (mixture μ K) = mixture μ (fun v => push f (K v)) := by
  funext w
  simp only [push, mixture, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem infoBits_push_output_le [DecidableEq W] (f : V → W) {μ : U → ℝ} {K : U → V → ℝ}
    (hμ : IsLaw μ) (hK : ∀ u, IsLaw (K u)) :
    infoBits μ (fun u => push f (K u)) ≤ infoBits μ K := by
  unfold infoBits
  rw [← push_mixture f μ K]
  apply Finset.sum_le_sum
  intro u _
  rcases (hμ.nonneg u).eq_or_lt with he | he
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact klBits_push_le f (hK u).nonneg (mixture_nonneg μ K hμ.nonneg (fun v => (hK v).nonneg))
    (fun _ hv => mixture_pos μ K hμ.nonneg (fun v => (hK v).nonneg) he hv)

omit [Fintype W] in
theorem push_comp [DecidableEq V] [DecidableEq W] (f : U → V) (g : V → W) (μ : U → ℝ) :
    push g (push f μ) = push (g ∘ f) μ := by
  funext w
  have he := push_expect f μ (fun v => if g v = w then (1:ℝ) else 0)
  simpa only [mul_ite,mul_one,mul_zero,← Finset.sum_filter,Function.comp_apply,push] using he

namespace Base
namespace Proc
variable {d : Nat} {R X Z Y A B : Type}
  [Fintype R] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]
variable (π : Proc d R X Z Y A B)

def rawFullLaw (t : Ctx R d) (m : Config (d+1)) (z : Bool) : Raw d → ℝ :=
  push (fun w : MatrixIn (d+1) × Config (d+1) =>
    (visibleA t.2 m w.2, setEntry t.2 z w.1, visibleB t.2 m w.2))
    (fun w => matrixPrior (d+1) w.1 * prior (d+1) w.2)

omit [Fintype R] in
theorem rawFullLaw_eq (t : Ctx R d) (m : Config (d+1)) (z : Bool) :
    rawFullLaw t m z = rawLaw t (shrink t.2 m) z := by
  funext w
  rw [rawFullLaw, rawLaw, push, push, Finset.sum_filter, Finset.sum_filter]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [visibleA_shrink, visibleB_shrink, rawPrior, pairRaw, ← mul_ite_zero, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := active_ignore t.2 (fun x =>
    if (extend t.2 (true,true) (alice (shrink t.2 m) x), setEntry t.2 z b,
        extend t.2 (true,true) (bob (shrink t.2 m) x)) = w then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp_all

def fullMarksBudget {T : Type} [Fintype T] (ν : R → ℝ) (P : R → X → Z → T) : ℝ :=
  ∑ t : Ctx R d, ctxLaw ν t * (∑ m, prior (d+1) m *
    infoBits (rawFullLaw t m false) (π.rawRun P t.1))

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem fullMarksBudget_eq {T : Type} [Fintype T] (ν : R → ℝ) (P : R → X → Z → T) :
    π.fullMarksBudget ν P = π.budget ν P := by
  simp only [fullMarksBudget, budget, rawFullLaw_eq]
  exact Finset.sum_congr rfl fun t _ => congrArg (ctxLaw ν t * ·)
    (active_ignore t.2 (fun m => infoBits (rawLaw t m false) (π.rawRun P t.1)))

omit [Fintype R] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B] in
theorem rawLaw_law (t : Ctx R d) (m : Config d) (z : Bool) :
    IsLaw (rawLaw t m z) := by
  constructor
  · intro w
    exact Finset.sum_nonneg (fun u _ => (rawPrior_law d).nonneg u)
  · unfold rawLaw
    have h := push_expect
      (fun w : MatrixIn (d+1) × Config d => pairRaw t m w.2 w.1 z) (rawPrior d) (fun _ => (1:ℝ))
    simpa only [mul_one, (rawPrior_law d).mass] using h

omit [Fintype R] in
theorem rawRun_transcript (r : R) (w : Raw d) [DecidableEq Y] [DecidableEq A] [DecidableEq B] :
    π.rawRun π.transcript r w = push Prod.fst (π.rawRun π.full r w) := by
  simp only [rawRun,rectLaw_push,push_comp,Function.comp_def,full,addRight]

theorem budget_transcript_le_full (ν : R → ℝ) (hν : IsLaw ν) :
    π.budget ν π.transcript ≤ π.budget ν π.full := by
  classical
  unfold budget
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ((ctxLaw_law hν).nonneg t)
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ((prior_law d).nonneg m)
  have he : π.rawRun π.transcript t.1 = fun w => push Prod.fst (π.rawRun π.full t.1 w) :=
    funext (fun w => π.rawRun_transcript t.1 w)
  rw [he]
  exact infoBits_push_output_le Prod.fst (rawLaw_law _ _ _) (π.rawRun_law π.full t.1)

end Proc
end Base
end
end Reach285
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc

variable {d : Nat} {R : Type} [Fintype R]

def labelLaw (ν : R → ℝ) (t : Label R d) : ℝ :=
  ctxLaw ν t.1 * prior (d+1) t.2.2 / (d:ℝ)^2

theorem label_average (ν : R → ℝ) (f : Label R d → ℝ) :
    ∑ t, labelLaw ν t * f t =
      ∑ c : Ctx R d, ∑ k : Site d, (ctxLaw ν c / (d:ℝ)^2) *
        (∑ m, prior (d+1) m * f (c,k,m)) := by
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold labelLaw
  ring

theorem labelLaw_law (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (labelLaw (d := d) ν) := by
  constructor
  · intro t
    exact div_nonneg (mul_nonneg ((ctxLaw_law hν).nonneg _) ((prior_law _).nonneg _)) (sq_nonneg _)
  · have he := label_average (d := d) ν (fun _ => 1)
    simp only [mul_one, (prior_law _).mass] at he
    rw [he]
    have h := (randomSite_law hd (ctxLaw_law (d := d) hν)).mass
    rw [Fintype.sum_prod_type] at h
    exact h

omit [Fintype R] in
theorem swapLabel_twice (t : Label R d) : swapLabel (swapLabel t) = t := by
  rcases t with ⟨⟨r,h⟩,k,m⟩
  simp only [swapLabel,inactive_reverseIndex,reverseIndex_twice]

def swapLabelEquiv (R : Type) (d : Nat) : Equiv.Perm (Label R d) where
  toFun := swapLabel
  invFun := swapLabel
  left_inv := swapLabel_twice
  right_inv := swapLabel_twice

omit [Fintype R] in
theorem labelLaw_swap (ν : R → ℝ) (t : Label R d) :
    labelLaw ν (swapLabel t) = labelLaw ν t := rfl

theorem label_average_swap (ν : R → ℝ) (f : Label R d → ℝ) :
    ∑ t, labelLaw ν t * f (swapLabel t) = ∑ t, labelLaw ν t * f t := by
  have he := Equiv.sum_comp (swapLabelEquiv R d) (fun t => labelLaw ν t * f t)
  change (∑ t, labelLaw ν (swapLabel t) * f (swapLabel t)) = _ at he
  simpa only [labelLaw_swap] using he

def trialSite (C : Type) (d : Nat) : C × Site d × Config d ≃ Trial C d where
  toFun t := (t.1,t.2.1.1,t.2.1.2,t.2.2)
  invFun t := (t.1,(t.2.1,t.2.2.1),t.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem switchTrial_average (ν : R → ℝ) (F : Trial (MatrixCtx R d) d → ℝ) :
    ∑ t, labelLaw ν t * (∑ b, matrixPrior (d+1) b * F (switchTrial t b)) =
      ∑ u, trialLaw d (matrixCtxLaw ν) u * F u := by
  rw [label_average]
  rw [← Equiv.sum_comp (matrixLast R d) (fun u => trialLaw d (matrixCtxLaw ν) u * F u)]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (trialSite (Ctx R d) d) (fun u =>
    ∑ b, trialLaw d (matrixCtxLaw ν) (matrixLast R d (u,b)) * F (matrixLast R d (u,b)))]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [switchTrial]
  rw [active_ignore c.2 (fun m => ∑ b, matrixPrior (d+1) b * F ((c,b),k.1,k.2,m))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
  change (ctxLaw ν c / (d:ℝ)^2) * (prior d m * (matrixPrior (d+1) b * F ((c,b),k.1,k.2,m))) =
    trialLaw d (matrixCtxLaw ν) ((c,b),k.1,k.2,m) * F ((c,b),k.1,k.2,m)
  unfold trialLaw matrixCtxLaw
  ring

def readReindex (R : Type) (d : Nat) :
    Ctx R d × Site d × Config d × Config d ≃ ForceBits.Context (Ctx R d) d × Site d where
  toFun t := ((t.1,t.2.2.1,t.2.2.2),t.2.1)
  invFun u := (u.1.1,u.2,u.1.2.1,u.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] in
theorem readTrial_swap (t : Label R d) (x : Config (d+1)) :
    readTrial (swapLabel t) x = ((t.1,shrink t.1.2 t.2.2,shrink t.1.2 x),t.2.1) := by
  rcases t with ⟨⟨r,h⟩,k,m⟩
  simp only [readTrial,swapLabel,inactive_reverseIndex,reverseIndex_twice]

theorem readTrial_average (ν : R → ℝ) (F : ForceBits.Context (Ctx R d) d × Site d → ℝ) :
    ∑ t, labelLaw ν t * (∑ x, prior (d+1) x * F (readTrial t x)) =
      ∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u * F u := by
  rw [← label_average_swap ν (fun t => ∑ x, prior (d+1) x * F (readTrial t x)), label_average]
  rw [← Equiv.sum_comp (readReindex R d) (fun u => randomSite d (ForceBits.baseline d (ctxLaw ν)) u * F u)]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [readTrial_swap]
  rw [active_ignore c.2 (fun m => ∑ x, prior (d+1) x * F ((c,m,shrink c.2 x),k))]
  have he (m : Config d) := active_ignore c.2 (fun x => F ((c,m,x),k))
  simp_rw [he]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
  change (ctxLaw ν c / (d:ℝ)^2) * (prior d m * (prior d x * F ((c,m,x),k))) =
    randomSite d (ForceBits.baseline d (ctxLaw ν)) ((c,m,x),k) * F ((c,m,x),k)
  unfold randomSite ForceBits.baseline
  ring

namespace Proc
variable {X Z Y A B : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]
variable (π : Proc d R X Z Y A B)

omit [Fintype B] in
theorem switchExpectation_average (ν : R → ℝ) :
    ∑ t, labelLaw ν t * π.switchExpectation t =
    ∑ u, trialLaw d (matrixCtxLaw ν) u *
      switchGap π.inputA π.inputB (fun t => π.pre t.1.1)
        (fun t => π.sendA t.1.1) (forceMatrixContext u) :=
  switchTrial_average ν (fun u => switchGap π.inputA π.inputB (fun t => π.pre t.1.1)
    (fun t => π.sendA t.1.1) (forceMatrixContext u))

omit [Fintype B] in
theorem readExpectation_average (ν : R → ℝ) :
    ∑ t, labelLaw ν t * π.readExpectation t =
    ∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u *
      tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
        (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true) := by
  refine Eq.trans ?_ (readTrial_average ν (fun u =>
    tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
       (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true)))
  refine Finset.sum_congr rfl fun t _ => congrArg (labelLaw ν t * ·) ?_
  unfold readExpectation
  refine Finset.sum_congr rfl fun x _ => congrArg (prior (d+1) x * ·) ?_
  simp only [readTrial,inactive_reverseIndex]

omit [Fintype B] in
theorem transfer_average_bound (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.budget ν π.pre ≤ L) (hS : π.budget ν π.transcript ≤ S) :
    tv (tagged (labelLaw ν) (fun t => (π.transfer t).atSite false false))
      (tagged (labelLaw ν) (fun t => (π.transfer t).atSite false true)) ≤
      2 * Real.sqrt (320 * Real.log 2 * L/d) + Real.sqrt (32 * Real.log 2 * S)/d := by
  rw [tagged_tv (labelLaw_law hd hν)]
  calc
    _ ≤ ∑ t, labelLaw ν t * (π.switchExpectation t + π.switchExpectation (swapLabel t) +
        π.readExpectation t) := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (π.transfer_local_bound t) ((labelLaw_law hd hν).nonneg t)
    _ = 2 * (∑ t, labelLaw ν t * π.switchExpectation t) +
        (∑ t, labelLaw ν t * π.readExpectation t) := by
      simp only [mul_add,Finset.sum_add_distrib,label_average_swap,two_mul]
    _ ≤ _ := by
      rw [π.switchExpectation_average,π.readExpectation_average]
      have hs := π.switch_budget_bound hd hν hL
      have hr := π.read_budget_bound hd hν hS
      linarith

end Proc
end
end Reach285.Base
end

section

namespace Reach285
noncomputable section
open OutputGap

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

omit [Fintype W] in
theorem tv_kernel_le (p q : U → ℝ) (K : U → V → ℝ) (hK : ∀ u, IsLaw (K u)) :
    tv (mixture p K) (mixture q K) ≤ tv p q := by
  unfold tv mixture
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ v, |∑ u, (p u - q u) * K u v| := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ v, ∑ u, |p u - q u| * K u v := by
      refine Finset.sum_le_sum fun v _ => ?_
      simpa only [abs_mul, abs_of_nonneg ((hK _).nonneg v)] using
        (Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun u => (p u - q u) * K u v))
    _ = ∑ u, |p u - q u| := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hK _).mass, mul_one]

omit [Fintype W] in
theorem mixture_tagged_push [DecidableEq W] [DecidableEq V] (μ : U → ℝ) (K : U → V → ℝ) (f : U → W) :
    push (fun w : U × V => (f w.1,w.2)) (tagged μ K) =
      mixture μ (fun u (v : W × V) => if f u = v.1 then K u v.2 else 0) := by
  classical
  funext vw
  rcases vw with ⟨v,w⟩
  rw [push,Finset.sum_filter,Fintype.sum_prod_type]
  unfold mixture tagged
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Prod.mk.injEq]
  by_cases h : f u = v
  · simp [h]
  · simp [h]

namespace Reweight

variable {d : Nat} {C T : Type} [Fintype C] [Fintype T]

theorem reweighted_expect_overwrite (ν : C → ℝ) (h : C → Site (d+1)) (f : C × Draw d → ℝ) :
    ∑ s, reweighted ν h s * f s =
      ∑ c, ∑ k : Site d, (ν c / (d:ℝ)^2) *
        (∑ w : Draw d, fair _ w * f (c,overwrite (needed (inactive (h c) k)) w)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ w : Draw d, ∑ k : Site d, (ν c / (d:ℝ)^2) *
        (fair _ w * (32 * inactiveEvent (h c) k w * f (c,w))) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [reweighted,weighted_eq_mixture, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ k : Site d, ∑ w : Draw d, (ν c / (d:ℝ)^2) *
        (fair _ w * (32 * inactiveEvent (h c) k w * f (c,w))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, force_inactive (h c) k (fun w => f (c,w))]

theorem tv_reweighted_kernel (hd : 0 < d) {ν : C → ℝ} (hν : IsLaw ν)
    (h : C → Site (d+1)) (K : C × Draw d → T → ℝ) (hK : ∀ s, IsLaw (K s)) :
    tv (mixture (reweighted ν h) K) (mixture (original ν) K) ≤
      Real.sqrt (6*(d:ℝ)+25) / d / 2 := by
  apply (tv_kernel_le _ _ K hK).trans
  unfold reweighted original
  rw [tv_joint ν hν.nonneg (fun a => weighted (fair _) (inactiveEvent (h a)))
    (fun _ => fair (Coord (d+1)))]
  have hb (c : C) := (inactive_reweight hd (h c)).2.2
  calc
    _ ≤ ∑ c, ν c * (Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2)/2) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb c) (hν.nonneg c)
    _ = _ := by
      rw [← Finset.sum_mul,hν.mass,one_mul,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]

end Reweight
end
end Reach285
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc

variable {d : Nat} {R X Z Y A B T : Type}
  [Fintype R] [DecidableEq R] [Fintype X] [Fintype Z]
  [Fintype Y] [Fintype A] [Fintype B] [Fintype T]

abbrev LatentLabel (R : Type) (d : Nat) := Ctx R d × Config (d+1)

def marksOf {G : Nat} (w : Coord G → Bool) : Config G :=
  fun i => (w (.inl (i,false)), w (.inr (.inl (i,false))))

theorem marksOf_assemble {G : Nat} (m x : Config G) (b : MatrixIn G) :
    marksOf (assemble m x b) = m := rfl

def rawFive {d : Nat} (h : Site (d+1)) (z : Bool) (w : Draw d) : Raw d :=
  let a := FiveLayers.left h z w
  let b := FiveLayers.right h w
  (fun i => (a.a i,a.a' i),a.matrix,fun i => (b.b i,b.b' i))

theorem rawFive_assemble {d : Nat} (h : Site (d+1)) (m x : Config (d+1))
    (b : MatrixIn (d+1)) (z : Bool) :
    rawFive h z (assemble m x (matrixFlip b)) =
      (visibleA h m x,setEntry h z b,visibleB h m x) := by
  unfold rawFive
  rw [five_left_eq,five_right_eq]
  rfl

theorem rawFive_views {d : Nat} (h : Site (d+1)) (z : Bool) (w : Draw d) :
    leftView (rawFive h z w).1 (rawFive h z w).2.1 = FiveLayers.left h z w ∧
      rightView (rawFive h z w).2.2 = FiveLayers.right h w := by
  constructor <;> rfl

def latentPrior (ν : R → ℝ) (t : LatentLabel R d) : ℝ :=
  ctxLaw ν t.1 * prior (d+1) t.2

omit [DecidableEq R] in
theorem latentPrior_law {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (latentPrior (d := d) ν) := by
  constructor
  · intro t
    exact mul_nonneg ((ctxLaw_law hν).nonneg _) ((prior_law _).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [latentPrior,← Finset.mul_sum,(prior_law _).mass,mul_one,(ctxLaw_law hν).mass]

def forcedLatent (t : Label R d) : LatentLabel R d :=
  (t.1,put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) t.2.2)

namespace Proc
variable (π : Proc d R X Z Y A B)

def conditional (P : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) (z : Bool) : T → ℝ :=
  mixture (matrixPrior (d+1)) (fun b => mixture (prior (d+1)) (fun x =>
    π.rawRun P c.1 (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x)))

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem conditional_eq_raw (P : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    π.conditional P c m z = mixture (rawFullLaw c m z) (π.rawRun P c.1) := by
  funext y
  unfold conditional mixture rawFullLaw
  rw [push_expect,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

def localLeft (c : Ctx R d) (m : Config (d+1)) (z : Bool) : X → ℝ :=
  mixture (matrixPrior (d+1)) (fun b => mixture (prior (d+1)) (fun x =>
    π.f c.1 (visibleA c.2 m x) (setEntry c.2 z b)))

def localRight (c : Ctx R d) (m : Config (d+1)) : Z → ℝ :=
  mixture (prior (d+1)) (fun x => π.g c.1 (visibleB c.2 m x))

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem conditional_factor (P : R → X → Z → T) (hP : ∀ r, Rectangular (P r))
    (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    π.conditional P c m z = rectLaw (π.localLeft c m z) (π.localRight c m) (P c.1) := by
  unfold localLeft
  rw [rectLaw_mix_left _ _ (hP c.1)]
  apply congrArg (mixture (matrixPrior (d+1)))
  funext b
  exact marked_rect_mixture m
    (fun a => π.f c.1 (put c.2.1 c.2.2 (true,true) a) (setEntry c.2 z b))
    (fun a => π.g c.1 (put c.2.1 c.2.2 (true,true) a)) (hP c.1)

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] in
theorem localRight_law (c : Ctx R d) (m : Config (d+1)) :
    IsLaw (π.localRight c m) :=
  (prior_law _).mix (fun _ => π.g_law ..)

omit [Fintype R] [DecidableEq R] in
theorem conditional_full_tv (c : Ctx R d) (m : Config (d+1)) :
    tv (π.conditional π.full c m false) (π.conditional π.full c m true) =
      tv (π.conditional π.transcript c m false) (π.conditional π.transcript c m true) := by
  have hf (r : R) : Rectangular (π.full r) :=
    (π.transcript_rect r).addRight (fun t => π.sendB r t.1)
  rw [π.conditional_factor π.full hf,π.conditional_factor π.full hf,
    π.conditional_factor π.transcript π.transcript_rect,π.conditional_factor π.transcript π.transcript_rect]
  exact tv_rectLaw_addRight (π.transcript_rect c.1) _ _ (π.localRight_law c m).nonneg
    (fun t => π.sendB c.1 t.1)

def observation (P : R → X → Z → T) (z : Bool) (s : Ctx R d × Draw d) :
    LatentLabel R d × T → ℝ :=
  fun v => if (s.1,marksOf s.2) = v.1 then π.rawRun P s.1.1 (rawFive s.1.2 z s.2) v.2 else 0

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem observation_law (P : R → X → Z → T) (z : Bool) (s : Ctx R d × Draw d) :
    IsLaw (π.observation P z s) := by
  constructor
  · intro v
    unfold observation
    split
    · exact (π.rawRun_law _ _ _).nonneg _
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have he (l : LatentLabel R d) :
        (∑ t : T, π.observation P z s (l,t)) = if (s.1,marksOf s.2) = l then 1 else 0 := by
      by_cases h : (s.1,marksOf s.2) = l
      · simp only [observation,h,if_true,(π.rawRun_law _ _ _).mass]
      · simp [observation,h]
    simp only [he,Finset.sum_ite_eq,Finset.mem_univ,if_true]

omit [Fintype R] [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem observation_assemble (P : R → X → Z → T) (z : Bool) (c : Ctx R d)
    (m x : Config (d+1)) (b : MatrixIn (d+1)) (v : LatentLabel R d × T) :
    π.observation P z (c,assemble m x (matrixFlip b)) v =
      if (c,m) = v.1 then π.rawRun P c.1
        (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x) v.2 else 0 := by
  simp only [observation,marksOf_assemble,rawFive_assemble]

def originalJoint (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    LatentLabel R d × T → ℝ :=
  mixture (original (ctxLaw ν)) (π.observation P z)

def reweightedJoint (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    LatentLabel R d × T → ℝ :=
  mixture (reweighted (ctxLaw ν) (fun c => c.2)) (π.observation P z)

omit [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem originalJoint_eq (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    π.originalJoint ν P z = tagged (latentPrior ν) (fun l => π.conditional P l.1 l.2 z) := by
  classical
  funext v
  unfold originalJoint mixture original
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← Finset.mul_sum]
  have he (c : Ctx R d) := fair_split_values (G := d+1) (fun w => π.observation P z (c,w) v)
  simp_rw [he]
  simp only [observation_assemble]
  calc
    _ = ∑ l : LatentLabel R d, if l = v.1 then latentPrior ν l * π.conditional P l.1 l.2 z v.2 else 0 := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : (c,m) = v.1
      · simp only [h,if_true,latentPrior,conditional,mixture, mul_assoc]
        have hm := congrFun (mixture_swap (matrixPrior (d+1)) (prior (d+1))
          (fun b x => π.rawRun P c.1 (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x))) v.2
        simp only [mixture] at hm
        rw [hm]
      · simp [h]
    _ = _ := by
      simp [tagged]

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem tv_originalJoint (ν : R → ℝ) (hν : IsLaw ν) (P : R → X → Z → T) :
    tv (π.originalJoint ν P false) (π.originalJoint ν P true) =
      ∑ c : Ctx R d, ctxLaw ν c * (∑ m, prior (d+1) m *
        tv (π.conditional P c m false) (π.conditional P c m true)) := by
  rw [π.originalJoint_eq,π.originalJoint_eq,tagged_tv (latentPrior_law hν), Fintype.sum_prod_type]
  simp only [latentPrior,mul_assoc,← Finset.mul_sum]

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem tv_reweightedJoint (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) (P : R → X → Z → T)
    (z : Bool) :
    tv (π.reweightedJoint ν P z) (π.originalJoint ν P z) ≤ Real.sqrt (6*(d:ℝ)+25) / d / 2 :=
  tv_reweighted_kernel hd (ctxLaw_law hν) (fun c => c.2) _ (π.observation_law P z)

omit [Fintype B] in
theorem forcedJoint_eq [DecidableEq Y] [DecidableEq A] (ν : R → ℝ) (z : Bool) :
    π.reweightedJoint ν π.transcript z =
      push (fun w : Label R d × (Y × A) => (forcedLatent w.1,w.2))
        (tagged (labelLaw ν) (fun t => (π.transfer t).atSite false z)) := by
  classical
  rw [mixture_tagged_push]
  funext v
  unfold reweightedJoint mixture
  rw [reweighted_expect_overwrite,label_average]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun k _ => congrArg (ctxLaw ν c / (d:ℝ)^2 * ·) ?_
  rw [fair_split_values]
  refine Finset.sum_congr rfl fun m _ => congrArg (prior (d+1) m * ·) ?_
  simp only [overwrite_assemble,observation_assemble]
  by_cases he : forcedLatent (c,k,m) = v.1
  · have he' : (c,put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m) = v.1 := he
    simp only [he,he',if_true]
    rw [π.forced_original]
    exact congrFun (mixture_swap (matrixPrior (d+1)) (prior (d+1)) (fun b x =>
      π.rawRun π.transcript c.1
        (visibleA c.2 (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m)
          (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) x),
         setEntry c.2 z (setEntry (inactive c.2 k) false b),
         visibleB c.2 (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m)
          (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) x)))) v.2
  · have he' : (c,put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m) ≠ v.1 := he
    simp [he,he']

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] in
theorem budget_nonneg_local (P : R → X → Z → T) (c : Ctx R d) (m : Config d) :
    0 ≤ infoBits (rawLaw c m false) (π.rawRun P c.1) :=
  infoBits_nonneg _ _ (rawLaw_law ..).nonneg (rawLaw_law ..).mass
    (fun _ => (π.rawRun_law ..).nonneg) (fun _ => (π.rawRun_law ..).mass)

omit [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] in
theorem budget_nonneg {ν : R → ℝ} (hν : IsLaw ν) (P : R → X → Z → T) :
    0 ≤ π.budget ν P := by
  unfold budget
  exact Finset.sum_nonneg fun c _ => mul_nonneg ((ctxLaw_law hν).nonneg c)
    (Finset.sum_nonneg fun m _ => mul_nonneg ((prior_law _).nonneg m) (π.budget_nonneg_local P c m))

theorem lemma2 [DecidableEq Y] [DecidableEq A] (hd : 2 ≤ d) {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.budget ν π.pre ≤ L) (hS : π.budget ν π.full ≤ S) :
    tv (π.originalJoint ν π.full false) (π.originalJoint ν π.full true) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  have hd' : 0 < d := by omega
  have hL0 := (π.budget_nonneg hν π.pre).trans hL
  have hS0 := (π.budget_nonneg hν π.full).trans hS
  have hT := (π.budget_transcript_le_full ν hν).trans hS
  have hF : tv (π.originalJoint ν π.full false) (π.originalJoint ν π.full true) =
      tv (π.originalJoint ν π.transcript false) (π.originalJoint ν π.transcript true) := by
    rw [π.tv_originalJoint ν hν,π.tv_originalJoint ν hν]
    simp only [π.conditional_full_tv]
  rw [hF]
  have h₀ := π.tv_reweightedJoint hd' hν π.transcript false
  have h₁ := π.tv_reweightedJoint hd' hν π.transcript true
  have h₂ : tv (π.reweightedJoint ν π.transcript false) (π.reweightedJoint ν π.transcript true) ≤
      2 * Real.sqrt (320 * Real.log 2 * L/d) + Real.sqrt (32 * Real.log 2 * S)/d := by
    rw [π.forcedJoint_eq,π.forcedJoint_eq]
    exact (tv_push _ _ _).trans (π.transfer_average_bound hd' hν hL hT)
  have htri := tv_triangle (π.originalJoint ν π.transcript false)
    (π.reweightedJoint ν π.transcript false) (π.originalJoint ν π.transcript true)
  have htri' := tv_triangle (π.reweightedJoint ν π.transcript false)
    (π.reweightedJoint ν π.transcript true) (π.originalJoint ν π.transcript true)
  rw [tv_symm (π.originalJoint ν π.transcript false) (π.reweightedJoint ν π.transcript false)] at htri
  apply le_trans _ (base_constant (d := d) (by exact_mod_cast hd) hL0 hS0)
  linarith only [h₀,h₁,h₂,htri,htri']

theorem lemma2_conditional [DecidableEq Y] [DecidableEq A] (hd : 2 ≤ d)
    {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.fullMarksBudget ν π.pre ≤ L) (hS : π.fullMarksBudget ν π.full ≤ S) :
    ∑ c : Ctx R d, ctxLaw ν c * (∑ m, prior (d+1) m *
      tv (mixture (rawFullLaw c m false) (π.rawRun π.full c.1))
         (mixture (rawFullLaw c m true) (π.rawRun π.full c.1))) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  rw [π.fullMarksBudget_eq] at hL hS
  simp_rw [← π.conditional_eq_raw]
  rw [← π.tv_originalJoint ν hν]
  exact π.lemma2 hd hν hL hS

end Proc
end
end Reach285.Base
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc FiveLayers AtlasA
open scoped Classical

variable {d : Nat} {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
theorem rawFullLaw_expect (c : Ctx R d) (m : Matching.Config (d+1))
    (z : Bool) (w : Raw d) :
    (∑ x, prior (d+1) x * (∑ b, matrixPrior (d+1) b *
      (if (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x) = w then (1:ℝ) else 0))) =
      rawFullLaw c m z w := by
  unfold rawFullLaw push
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x) = w
  · simp [h]
    ring
  · simp [h]

variable {X Z Y A B T : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B] [Fintype T]

namespace Proc
variable (π : Proc d R X Z Y A B)

end Proc
end

noncomputable section
open OutputGap

end
end Reach285.Base
end

section

namespace Reach285.BasePadded
noncomputable section
open AtlasA Reweight
variable {G : Nat}

abbrev Node (G : Nat) := FiveLayers.Node G ⊕ Fin 11

def label (G : Nat) : Node G ≃ Fin (4*G+13) :=
  (Equiv.sumCongr (FiveLayers.label G) (Equiv.refl (Fin 11))).trans
    (Fintype.equivFinOfCardEq (by simp))

def src : Node G := .inl .src
def dst : Node G := .inr ⟨10, by decide⟩

def stage : Node G → Nat
  | .inl .src => 0
  | .inl (.l _) => 1
  | .inl (.u _) => 2
  | .inl (.v _) => 3
  | .inl (.r _) => 4
  | .inl .dst => 5
  | .inr i => 6+i.val

def publicArc : Node G → Node G → Bool
  | .inl .dst, .inr k => decide (k.val = 0)
  | .inr i, .inr j => decide (j.val = i.val+1)
  | _, _ => false

def leftArc (a : FiveLayers.Left G) (x y : Node G) : Bool :=
  match x,y with
  | .inl x, .inl y => FiveLayers.leftArc a x y
  | x,y => publicArc x y

def rightArc (b : FiveLayers.Right G) : Node G → Node G → Bool
  | .inl x, .inl y => FiveLayers.rightArc b x y
  | _, _ => false

def asGraph (e : Node G → Node G → Bool) : Graph (4*G+13) :=
  fun i j => e ((label G).symm i) ((label G).symm j)

def graph (a : FiveLayers.Left G) (b : FiveLayers.Right G) : Graph (4*G+13) :=
  asGraph (fun x y => leftArc a x y || rightArc b x y)

theorem graph_on (a : FiveLayers.Left G) (b : FiveLayers.Right G) (x y : Node G) :
    graph a b (label G x) (label G y) = (leftArc a x y || rightArc b x y) := by
  simp [graph,asGraph]

theorem stage_le (x : Node G) : stage x ≤ 16 := by
  rcases x with x | i
  · cases x <;> simp [stage]
  · have := i.isLt
    simp [stage]; omega

theorem stage_zero (x : Node G) : stage x = 0 ↔ x = src := by
  rcases x with x | i
  · cases x <;> simp [stage,src]
  · simp [stage,src]

theorem stage_last (x : Node G) : stage x = 16 ↔ x = dst := by
  rcases x with x | i
  · cases x <;> simp [stage,dst]
  · simp [stage,dst,Fin.ext_iff]; omega

theorem arc_step (a : FiveLayers.Left G) (b : FiveLayers.Right G) (x y : Node G)
    (he : (leftArc a x y || rightArc b x y) = true) : stage y = stage x+1 := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [leftArc,rightArc,FiveLayers.leftArc,
      FiveLayers.rightArc,stage] at he ⊢
  · cases x <;> simp [leftArc,rightArc,publicArc,stage] at he ⊢
    omega
  · cases y <;> simp [leftArc,rightArc,publicArc] at he
  · simp [leftArc,rightArc,publicArc,stage] at he ⊢
    omega

def visited (h : Site G) (z : Bool) (w : Coord G → Bool) : Node G → Prop
  | .inl x => FiveLayers.visited h z w x
  | .inr _ => z = true

theorem visited_step (h : Site G) (z : Bool) (w : Coord G → Bool) (x y : Node G)
    (hi : visited h z w x)
    (he : (leftArc (FiveLayers.left h z w) x y || rightArc (FiveLayers.right h w) x y) = true) :
    visited h z w y := by
  rcases x with x|i <;> rcases y with y|j
  · exact FiveLayers.visited_step h z w x y hi he
  · cases x <;> simp [leftArc,rightArc,publicArc,visited,FiveLayers.visited] at he hi ⊢
    exact hi
  · cases y <;> simp [leftArc,rightArc,publicArc] at he
  · exact hi

theorem reachable_iff (h : Site G) (z : Bool) (w : Coord G → Bool) :
    reachable (graph (FiveLayers.left h z w) (FiveLayers.right h w))
      (label G src) (label G dst) ↔ z = true := by
  constructor
  · intro hr
    have hs : ∀ i j, visited h z w ((label G).symm i) →
        graph (FiveLayers.left h z w) (FiveLayers.right h w) i j = true →
        visited h z w ((label G).symm j) :=
      fun _ _ => visited_step h z w _ _
    have hi := FiveLayers.invariant (fun i => visited h z w ((label G).symm i))
      (by simp [src,visited,FiveLayers.visited]) hs hr
    simpa [dst,visited] using hi
  · intro hz
    refine ⟨[label G (.inl (.l h.1)), label G (.inl (.u h.1)),
      label G (.inl (.v h.2)), label G (.inl (.r h.2)), label G (.inl .dst),
      label G (.inr 0), label G (.inr 1), label G (.inr 2), label G (.inr 3),
      label G (.inr 4), label G (.inr 5), label G (.inr 6), label G (.inr 7),
      label G (.inr 8), label G (.inr 9), label G (.inr 10)], ?_⟩
    simp [walk,src,dst,graph_on,leftArc,rightArc,publicArc,FiveLayers.leftArc,
      FiveLayers.rightArc,FiveLayers.left,FiveLayers.right,pairBits,matrixBit,hz]

end
end Reach285.BasePadded
end

section

namespace Reach285.Geo
noncomputable section
open scoped BigOperators
abbrev Vec (p : Nat) := Fin p → ℤ
abbrev Digit (p H : Nat) := Fin p → Fin H

def vec {p H : Nat} (x : Digit p H) : Vec p := fun i => (x i).val

def scale {p : Nat} (k : ℤ) (x : Vec p) : Vec p := fun i => k*x i

def ip {p : Nat} (x y : Vec p) : ℤ := ∑ i, x i*y i

def sq {p : Nat} (x : Vec p) : ℤ := ip x x

variable {p H : Nat}

theorem digit_range (x : Digit p H) (i : Fin p) : 0 ≤ vec x i ∧ vec x i < (H:ℤ) := by
  change 0 ≤ ((x i).val:ℤ) ∧ ((x i).val:ℤ) < (H:ℤ)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (x i).isLt⟩

theorem vec_injective : Function.Injective (vec : Digit p H → Vec p) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrFun h i
  change ((x i).val:ℤ) = ((y i).val:ℤ) at he
  exact_mod_cast he

theorem sq_nonneg (x : Vec p) : 0 ≤ sq x := by
  unfold sq ip
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_zero (x : Vec p) : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : 0 ≤ x i*x i := mul_self_nonneg _
    have hle : x i*x i ≤ sq x :=
      Finset.single_le_sum (f := fun i => x i*x i) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [h] at hle
    have : x i = 0 := by nlinarith
    exact this
  · rintro rfl
    simp [sq,ip]

theorem ip_add_left (x y z : Vec p) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem ip_add_right (x y z : Vec p) : ip x (y+z) = ip x y + ip x z := by
  simp [ip,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem ip_sub_left (x y z : Vec p) : ip (x-y) z = ip x z - ip y z := by
  simp [ip,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ip_sub_right (x y z : Vec p) : ip x (y-z) = ip x y - ip x z := by
  simp [ip,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem ip_scale_left (k : ℤ) (x y : Vec p) : ip (scale k x) y = k*ip x y := by
  simp [ip,scale,mul_assoc,Finset.mul_sum]

theorem ip_scale_right (k : ℤ) (x y : Vec p) : ip x (scale k y) = k*ip x y := by
  simp [ip,scale,Finset.mul_sum,mul_left_comm]

theorem ip_symm (x y : Vec p) : ip x y = ip y x := by simp [ip,mul_comm]

@[simp]
theorem ip_zero_left (x : Vec p) : ip 0 x = 0 := by simp [ip]
@[simp]
theorem ip_zero_right (x : Vec p) : ip x 0 = 0 := by simp [ip]

theorem sq_add (x y : Vec p) : sq (x+y) = sq x + 2*ip x y + sq y := by
  simp only [sq,ip_add_left,ip_add_right]
  rw [ip_symm y x]
  ring

theorem sq_sub (x y : Vec p) : sq (x-y) = sq x - 2*ip x y + sq y := by
  simp only [sq,ip_sub_left,ip_sub_right]
  rw [ip_symm y x]
  ring

theorem sq_scale (k : ℤ) (x : Vec p) : sq (scale k x) = k^2*sq x := by
  simp only [sq,ip_scale_left,ip_scale_right]
  ring

def R (H : Nat) : ℤ := 65536 * (H:ℤ)
def Q (H : Nat) : ℤ := 16*R H

theorem R_pos (h : 0 < H) : 0 < R H := by unfold R; positivity
theorem Q_pos (h : 0 < H) : 0 < Q H := by unfold Q; have := R_pos h; positivity

structure Frame (p : Nat) where
  P : Vec p
  V : Vec p
  T : ℤ

def root (p : Nat) : Frame p := ⟨0,0,0⟩

def pos (f : Frame p) (j : Nat) : Vec p := f.P + scale j f.V
def clock (f : Frame p) (j : Nat) : ℤ := f.T + (j:ℤ)*sq f.V

def child (f : Frame p) (j : Nat) (v Y : Digit p H) : Frame p where
  P := scale (Q H) (pos f j) + vec Y
  V := scale (R H) f.V + vec v
  T := R H * Q H * clock f j + 2*R H*ip f.V (vec Y)

theorem pos_next (f : Frame p) (j : Nat) : pos f (j+1) = pos f j + f.V := by
  funext i
  simp [pos,scale]; ring

theorem clock_next (f : Frame p) (j : Nat) :
    clock f (j+1) = clock f j + sq f.V := by simp [clock]; ring

theorem child_pos_start (f : Frame p) (j : Nat) (v Y : Digit p H) :
    pos (child f j v Y) 0 = scale (Q H) (pos f j) + vec Y := by
  funext i; simp [pos,child,scale]

theorem child_pos_end (f : Frame p) (j : Nat) (v Y : Digit p H) :
    pos (child f j v Y) 16 = scale (Q H) (pos f (j+1)) + vec Y + scale 16 (vec v) := by
  rw [pos_next]
  funext i
  simp [pos,child,scale,Q]
  ring

theorem child_clock_start (f : Frame p) (j : Nat) (v Y : Digit p H) :
    clock (child f j v Y) 0 = R H*Q H*clock f j + 2*R H*ip f.V (vec Y) := by
  simp [clock,child]

theorem child_clock_end (f : Frame p) (j : Nat) (v Y : Digit p H) :
    clock (child f j v Y) 16 =
      R H*Q H*clock f (j+1) + 2*R H*ip f.V (vec Y+scale 16 (vec v)) + 16*sq (vec v) := by
  rw [clock_next]
  simp only [clock,child, Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,sq_add,sq_scale,ip_scale_left,ip_add_right,ip_scale_right,Q]
  ring

theorem digit_unique {r a b x y : ℤ} (hr : 0 < r)
    (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < r)
    (h : r*a+x = r*b+y) : a = b ∧ x = y := by
  have he (a x : ℤ) (hx : 0 ≤ x ∧ x < r) : (r*a+x) % r = x := by
    rw [Int.add_emod,Int.mul_emod_right,zero_add,Int.emod_emod]
    exact Int.emod_eq_of_lt hx.1 hx.2
  have hh := congrArg (fun t => t % r) h
  rw [he a x hx,he b y hy] at hh
  refine ⟨?_,hh⟩
  exact mul_left_cancel₀ hr.ne' (by omega : r*a = r*b)

theorem decode_digits {r : ℤ} (hr : (H:ℤ) ≤ r) (hh : 0 < H)
    {a b : Vec p} {x y : Digit p H}
    (he : scale r a + vec x = scale r b + vec y) :
    a = b ∧ x = y := by
  have hp : 0 < r := lt_of_lt_of_le (by exact_mod_cast hh) hr
  have h (i : Fin p) := digit_unique hp
    ⟨(digit_range x i).1,(digit_range x i).2.trans_le hr⟩
    ⟨(digit_range y i).1,(digit_range y i).2.trans_le hr⟩
    (congrFun he i)
  exact ⟨funext fun i => (h i).1, vec_injective (funext fun i => (h i).2)⟩

theorem decode_child (hh : 0 < H) {f g : Frame p} {j i : Nat}
    {v w Y Z : Digit p H} (hV : (child f j v Y).V = (child g j w Z).V)
    (hP : pos (child f j v Y) i = pos (child g j w Z) i) :
    f.V = g.V ∧ pos f j = pos g j ∧ v = w ∧ Y = Z := by
  have hR : (H:ℤ) ≤ R H := by unfold R; omega
  have hQ : (H:ℤ) ≤ Q H := by unfold Q R; omega
  have hv := decode_digits hR hh hV
  unfold pos at *
  rw [hV,add_left_inj] at hP
  have hy := decode_digits hQ hh hP
  exact ⟨hv.1,hy.1,hv.2,hy.2⟩

end
end Reach285.Geo
end

section

namespace Reach285.Geo
noncomputable section
open scoped BigOperators
variable {H : Nat}

def Good (H q : Nat) (f : Frame 128) : Prop :=
  (∀ i, 0 ≤ f.V i ∧ 32768*f.V i+1 ≤ R H^q) ∧
  (∀ j ≤ 16, ∀ i, 0 ≤ pos f j i ∧ pos f j i+R H^q ≤ Q H^q) ∧
  (∀ j ≤ 16, 0 ≤ clock f j ∧ clock f j+(R H^q)^2 ≤ (R H*Q H)^q)

theorem good_root (H : Nat) : Good H 0 (root 128) := by
  simp [Good,root,pos,clock,scale,sq,ip]

theorem good_child (hh : 0 < H) {q j : Nat} (hj : j ≤ 16) {f : Frame 128}
    (hf : Good H q f) (v Y : Digit 128 H) : Good H (q+1) (child f j v Y) := by
  rcases hf with ⟨hV,hP,hT⟩
  have hr := R_pos hh
  have hQ := Q_pos hh
  have hpow : 1 ≤ R H^q := one_le_pow₀ (by omega : 1 ≤ R H)
  have hnext : R H^q * R H = R H^(q+1) := by rw [pow_succ]
  have hs : 0 < R H^(q+1) := pow_pos hr _
  have hD (x : Digit 128 H) (i : Fin 128) : 0 ≤ vec x i ∧ 32768*vec x i+1 ≤ R H := by
    have := digit_range x i
    unfold R
    omega
  have hW (i : Fin 128) : 0 ≤ (child f j v Y).V i ∧
      32768*(child f j v Y).V i+1 ≤ R H^(q+1) := by
    change 0 ≤ R H*f.V i+vec v i ∧ 32768*(R H*f.V i+vec v i)+1 ≤ R H^(q+1)
    have hm := mul_le_mul_of_nonneg_left (hV i).2 hr.le
    have hp := mul_nonneg hr.le (hV i).1
    rw [← hnext]
    constructor
    · linarith [(hD v i).1]
    · nlinarith [(hD v i).2]
  have hY (i : Fin 128) : 0 ≤ vec Y i ∧ 32768*vec Y i ≤ R H := by
    have := hD Y i
    omega
  have hY' (i : Fin 128) : 32768*vec Y i ≤ R H^(q+1) := by
    rw [← hnext]
    exact (hY i).2.trans (by nlinarith)
  refine ⟨hW,?_,?_⟩
  · intro k hk i
    have hki : (k:ℤ) ≤ 16 := by exact_mod_cast hk
    have hk0 : (0:ℤ) ≤ k := Int.natCast_nonneg _
    have hinc : vec Y i + (k:ℤ)*(child f j v Y).V i ≤ R H^(q+1) := by
      have hmul := mul_le_mul_of_nonneg_right hki (hW i).1
      linarith [hY' i,(hW i).2]
    have hPmul := mul_le_mul_of_nonneg_left (hP j hj i).2 hQ.le
    have hslack : 2*R H^(q+1) ≤ Q H*R H^q := by
      rw [← hnext,Q]
      nlinarith [mul_nonneg hr.le (show 0 ≤ R H^q by omega)]
    change 0 ≤ Q H*pos f j i+vec Y i+(k:ℤ)*(child f j v Y).V i ∧
      Q H*pos f j i+vec Y i+(k:ℤ)*(child f j v Y).V i+R H^(q+1) ≤ Q H^(q+1)
    rw [show Q H^(q+1) = Q H^q * Q H from pow_succ _ _]
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg hQ.le (hP j hj i).1) (hY i).1)
        (mul_nonneg hk0 (hW i).1)
    · nlinarith
  · intro k hk
    have hki : (k:ℤ) ≤ 16 := by exact_mod_cast hk
    have hk0 : (0:ℤ) ≤ k := Int.natCast_nonneg _
    have hi0 : 0 ≤ ip f.V (vec Y) :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hV i).1 (hY i).1
    have hVY (i : Fin 128) : 32768^2*(f.V i*vec Y i) ≤ R H^(q+1) := by
      have h1 : 32768*f.V i ≤ R H^q := by linarith [(hV i).2]
      have h2 := mul_le_mul h1 (hY i).2 (mul_nonneg (by norm_num) (hY i).1) (by omega : 0 ≤ R H^q)
      rw [← hnext]
      nlinarith only [h2]
    have hip : 32768^2*ip f.V (vec Y) ≤ 128*R H^(q+1) := by
      unfold ip
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 128))) (fun i _ => hVY i)
    have hWi (i : Fin 128) : 32768^2*((child f j v Y).V i*(child f j v Y).V i) ≤ (R H^(q+1))^2 := by
      have h1 : 32768*(child f j v Y).V i ≤ R H^(q+1) := by linarith [(hW i).2]
      have h2 := mul_le_mul h1 h1 (by linarith [(hW i).1]) hs.le
      nlinarith only [h2]
    have hsq : 32768^2*sq (child f j v Y).V ≤ 128*(R H^(q+1))^2 := by
      unfold sq ip
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 128))) (fun i _ => hWi i)
    have hRR : R H ≤ R H^(q+1) := by rw [← hnext]; nlinarith
    have h1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ 2*R H by omega)
    have h2 := mul_le_mul_of_nonneg_left hsq hk0
    have h3 := mul_le_mul_of_nonneg_right hRR hs.le
    have h4 := mul_le_mul_of_nonneg_right hki (sq_nonneg (child f j v Y).V)
    have hinc : 2*R H*ip f.V (vec Y)+(k:ℤ)*sq (child f j v Y).V ≤ (R H^(q+1))^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hki (show 0 ≤ (R H^(q+1))^2 by positivity)]
    have hslack : 2*(R H^(q+1))^2 ≤ R H*Q H*(R H^q)^2 := by
      rw [← hnext,Q]
      nlinarith only [show 0 ≤ (R H^q*R H)^2 by positivity]
    have hTmul := mul_le_mul_of_nonneg_left (hT j hj).2 (mul_nonneg hr.le hQ.le)
    change 0 ≤ R H*Q H*clock f j+2*R H*ip f.V (vec Y)+(k:ℤ)*sq (child f j v Y).V ∧
      R H*Q H*clock f j+2*R H*ip f.V (vec Y)+(k:ℤ)*sq (child f j v Y).V+
        (R H^(q+1))^2 ≤ (R H*Q H)^(q+1)
    rw [show (R H*Q H)^(q+1) = (R H*Q H)^q*(R H*Q H) from pow_succ _ _]
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hr.le hQ.le) (hT j hj).1)
        (mul_nonneg (by omega) hi0)) (mul_nonneg hk0 (sq_nonneg _))
    · nlinarith

end
end Reach285.Geo
end

section

namespace Reach285.Geo
noncomputable section
open scoped Classical BigOperators
variable {p H : Nat}

def zeroDigit (h : 0 < H) : Digit p H := fun _ => ⟨0,h⟩

theorem digit_card (p H : Nat) : Fintype.card (Digit p H) = H^p := by simp [Digit]

theorem ip_digit_bound (v Y : Digit p H) : 0 ≤ ip (vec v) (vec Y) ∧
    ip (vec v) (vec Y) ≤ (p:ℤ)*(H:ℤ)^2 := by
  unfold ip
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (digit_range v i).1 (digit_range Y i).1)
  · calc
      _ ≤ ∑ _ : Fin p, (H:ℤ)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hv := digit_range v i
        have hy := digit_range Y i
        nlinarith only [mul_le_mul hv.2.le hy.2.le hy.1 (Int.natCast_nonneg H)]
      _ = _ := by simp

def fibreIndex (v Y : Digit p H) : Fin (p*H^2+1) :=
  ⟨(ip (vec v) (vec Y)).toNat, by
    have h := (ip_digit_bound v Y).2
    have he := Int.toNat_of_nonneg (ip_digit_bound v Y).1
    have hh : ((ip (vec v) (vec Y)).toNat:ℤ) ≤ ((p*H^2:Nat):ℤ) := by
      push_cast; rwa [he]
    exact Nat.lt_succ_of_le (by exact_mod_cast hh)⟩

theorem fibreIndex_eq (v Y Z : Digit p H) :
    fibreIndex v Y = fibreIndex v Z ↔ ip (vec v) (vec Y) = ip (vec v) (vec Z) := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change (ip (vec v) (vec Y)).toNat = (ip (vec v) (vec Z)).toNat at he
    have hcast := congrArg (fun n : Nat => (n:ℤ)) he
    rwa [Int.toNat_of_nonneg (ip_digit_bound v Y).1,Int.toNat_of_nonneg (ip_digit_bound v Z).1] at hcast
  · intro h
    apply Fin.ext
    simp [fibreIndex,h]

def fibre (v : Digit p H) (k : Fin (p*H^2+1)) : Finset (Digit p H) :=
  Finset.univ.filter (fun Y => fibreIndex v Y = k)

def bestSize (v : Digit p H) : Nat :=
  Finset.univ.sup (fun k : Fin (p*H^2+1) => (fibre v k).card)

theorem best_exists (v : Digit p H) :
    ∃ k, (fibre v k).card = bestSize v := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ
    (⟨(0 : Fin (p*H^2+1)),Finset.mem_univ _⟩) (fun k => (fibre v k).card)
  exact ⟨k,hk.symm⟩

theorem best_bound (v : Digit p H) : H^p ≤ (p*H^2+1)*bestSize v := by
  have hsum : H^p = ∑ k : Fin (p*H^2+1), (fibre v k).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fibreIndex v) (s := Finset.univ) (t := Finset.univ)
      (by simp)
    simpa [fibre,digit_card] using h
  rw [hsum]
  calc
    _ ≤ ∑ _ : Fin (p*H^2+1), bestSize v := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.le_sup (f := fun k => (fibre v k).card) (Finset.mem_univ k)
    _ = _ := by simp

def candidateCount (hh : 0 < H) (p : Nat) : Nat :=
  Finset.univ.inf' ⟨zeroDigit (p := p) hh,Finset.mem_univ _⟩ bestSize

theorem count_le_best (hh : 0 < H) (v : Digit p H) : candidateCount hh p ≤ bestSize v :=
  Finset.inf'_le _ (Finset.mem_univ v)

theorem count_bound (hh : 0 < H) : H^p ≤ (p*H^2+1)*candidateCount hh p := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' (f := bestSize)
    (s := Finset.univ) ⟨zeroDigit (p := p) hh,Finset.mem_univ _⟩
  rw [candidateCount,hv]
  exact best_bound v

theorem count_pos (hh : 0 < H) : 0 < candidateCount hh p := by
  have h := count_bound (p := p) hh
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
  have : 0 < H^p := pow_pos hh _
  omega

structure Fibres (p H t : Nat) where
  pick : Digit p H → Fin t → Digit p H
  injective : ∀ v, Function.Injective (pick v)
  constant : ∀ v k l, ip (vec v) (vec (pick v k)) = ip (vec v) (vec (pick v l))

def makeFibres (hh : 0 < H) (p : Nat) : Fibres p H (candidateCount hh p) := by
  classical
  let k (v : Digit p H) := (best_exists v).choose
  have hk (v : Digit p H) : (fibre v (k v)).card = bestSize v := (best_exists v).choose_spec
  have le (v : Digit p H) : candidateCount hh p ≤ (fibre v (k v)).card := by
    rw [hk]; exact count_le_best hh v
  let e (v : Digit p H) : Fin (candidateCount hh p) ↪ {x // x ∈ fibre v (k v)} :=
    (Fin.castLEEmb (le v)).trans ((fibre v (k v)).equivFin).symm.toEmbedding
  refine ⟨fun v i => (e v i).val,?_,?_⟩
  · intro v i j h
    exact (e v).injective (Subtype.ext h)
  · intro v i j
    apply (fibreIndex_eq v _ _).mp
    have h1 := (e v i).property
    have h2 := (e v j).property
    simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
    exact h1.trans h2.symm

end
end Reach285.Geo
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo

inductive Shape where
  | leaf (G : Nat)
  | fork (A B : Shape)
  deriving DecidableEq

inductive Parent (G : Type) where
  | start
  | l1 (g : G)
  | l4 (g : G)
  | l5 (g : G)
  | r8 (g : G)
  | r9 (g : G)
  | r12 (g : G)
  | t13
  | t14
  | t15
  | finish
  deriving DecidableEq, Fintype

def Parent.time {G : Type} : Parent G → Nat
  | .start => 0
  | .l1 _ => 1
  | .l4 _ => 4
  | .l5 _ => 5
  | .r8 _ => 8
  | .r9 _ => 9
  | .r12 _ => 12
  | .t13 => 13
  | .t14 => 14
  | .t15 => 15
  | .finish => 16

def Parent.layer {G : Type} (a b : Nat) : Parent G → Nat
  | .start => 0
  | .l1 _ => 1
  | .l4 _ => a+3
  | .l5 _ => a+4
  | .r8 _ => a+b+6
  | .r9 _ => a+b+7
  | .r12 _ => 2*a+b+9
  | .t13 => 2*a+b+10
  | .t14 => 2*a+b+11
  | .t15 => 2*a+b+12
  | .finish => 2*a+b+13

abbrev Place (G : Type) : Shape → Type
  | .leaf n => BasePadded.Node n
  | .fork A B => Parent G ⊕ ((G × Place G A) ⊕ (Place G B ⊕ (G × Place G A)))

abbrev Logical (G : Type) (t : Nat) : Shape → Type
  | .leaf n => BasePadded.Node n
  | .fork A B => Parent G ⊕ ((G × Fin t × Logical G t A) ⊕
      ((G × Fin t × Logical G t B) ⊕ (G × Fin t × Logical G t A)))

instance (n : Nat) : Fintype (FiveLayers.Node n) :=
  Fintype.ofEquiv _ (FiveLayers.label n).symm

instance placeFinite (G : Type) [Fintype G] (s : Shape) : Fintype (Place G s) := by
  induction s with
  | leaf n => exact inferInstanceAs (Fintype (BasePadded.Node n))
  | fork A B ia ib =>
    letI : Fintype (Place G A) := ia
    letI : Fintype (Place G B) := ib
    exact inferInstanceAs (Fintype (Parent G ⊕ ((G × Place G A) ⊕ (Place G B ⊕ (G × Place G A)))))

instance logicalFinite (G : Type) [Fintype G] (t : Nat) (s : Shape) : Fintype (Logical G t s) := by
  induction s with
  | leaf n => exact inferInstanceAs (Fintype (BasePadded.Node n))
  | fork A B ia ib =>
    letI : Fintype (Logical G t A) := ia
    letI : Fintype (Logical G t B) := ib
    exact inferInstanceAs (Fintype (Parent G ⊕ ((G × Fin t × Logical G t A) ⊕
      ((G × Fin t × Logical G t B) ⊕ (G × Fin t × Logical G t A)))))

variable {G : Type} {t : Nat}

def place : (s : Shape) → Logical G t s → Place G s
  | .leaf _, x => x
  | .fork _ _, .inl x => .inl x
  | .fork A _, .inr (.inl (g,_,x)) => .inr (.inl (g,place A x))
  | .fork _ B, .inr (.inr (.inl (_,_,x))) => .inr (.inr (.inl (place B x)))
  | .fork A _, .inr (.inr (.inr (g,_,x))) => .inr (.inr (.inr (g,place A x)))

def start : (s : Shape) → Logical G t s
  | .leaf _ => BasePadded.src
  | .fork _ _ => .inl .start

def finish : (s : Shape) → Logical G t s
  | .leaf _ => BasePadded.dst
  | .fork _ _ => .inl .finish

def firstPlace : (s : Shape) → Place G s
  | .leaf _ => BasePadded.src
  | .fork _ _ => .inl .start

def lastPlace : (s : Shape) → Place G s
  | .leaf _ => BasePadded.dst
  | .fork _ _ => .inl .finish

def length : Shape → Nat
  | .leaf _ => 16
  | .fork A B => 13+2*length A+length B

def layer : (s : Shape) → Place G s → Nat
  | .leaf _, x => BasePadded.stage x
  | .fork A B, .inl x => x.layer (length A) (length B)
  | .fork A _, .inr (.inl (_,x)) => 2+layer A x
  | .fork A B, .inr (.inr (.inl x)) => length A+5+layer B x
  | .fork A B, .inr (.inr (.inr (_,x))) => length A+length B+8+layer A x

def time : (s : Shape) → Place G s → Nat
  | .leaf _, x => BasePadded.stage x
  | .fork _ _, .inl x => x.time
  | .fork A _, .inr (.inl (_,x)) => time A x
  | .fork _ B, .inr (.inr (.inl x)) => time B x
  | .fork A _, .inr (.inr (.inr (_,x))) => time A x

def depth : (s : Shape) → Place G s → Nat
  | .leaf _, _ => 0
  | .fork _ _, .inl _ => 0
  | .fork A _, .inr (.inl (_,x)) => depth A x+1
  | .fork _ B, .inr (.inr (.inl x)) => depth B x+1
  | .fork A _, .inr (.inr (.inr (_,x))) => depth A x+1

theorem place_start (s : Shape) : place s (start (G := G) (t := t) s) = firstPlace s := by
  cases s <;> rfl

theorem place_finish (s : Shape) : place s (finish (G := G) (t := t) s) = lastPlace s := by
  cases s <;> rfl

theorem layer_start (s : Shape) : layer s (firstPlace (G := G) s) = 0 := by cases s <;> rfl

theorem layer_finish (s : Shape) : layer s (lastPlace (G := G) s) = length s := by
  cases s <;> simp [layer,lastPlace,length,BasePadded.dst,BasePadded.stage,Parent.layer] <;> omega

theorem time_start (s : Shape) : time s (firstPlace (G := G) s) = 0 := by cases s <;> rfl
theorem time_finish (s : Shape) : time s (lastPlace (G := G) s) = 16 := by cases s <;> rfl

theorem layer_le (s : Shape) (x : Place G s) : layer s x ≤ length s := by
  induction s with
  | leaf n => exact BasePadded.stage_le x
  | fork A B ia ib =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [layer,Parent.layer,length] <;> omega
    · have := ia x
      simp [layer,length]; omega
    · have := ib x
      simp [layer,length]; omega
    · have := ia x
      simp [layer,length]; omega

theorem layer_zero (s : Shape) (x : Place G s) : layer s x = 0 ↔ x = firstPlace s := by
  cases s with
  | leaf n => exact BasePadded.stage_zero x
  | fork A B =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [layer,Parent.layer,firstPlace]
    all_goals simp [layer,firstPlace]

theorem layer_last (s : Shape) (x : Place G s) : layer s x = length s ↔ x = lastPlace s := by
  cases s with
  | leaf n => exact BasePadded.stage_last x
  | fork A B =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [layer,Parent.layer,lastPlace,length] <;> omega
    · have := layer_le A x
      simp [layer,lastPlace,length]; omega
    · have := layer_le B x
      simp [layer,lastPlace,length]; omega
    · have := layer_le A x
      simp [layer,lastPlace,length]; omega

inductive ParentArc : Parent G → Parent G → Prop
  | choose (g : G) : ParentArc .start (.l1 g)
  | leftKeep (g : G) : ParentArc (.l4 g) (.l5 g)
  | rightKeep (g : G) : ParentArc (.r8 g) (.r9 g)
  | merge (g : G) : ParentArc (.r12 g) .t13
  | tail13 : ParentArc .t13 .t14
  | tail14 : ParentArc .t14 .t15
  | tail15 : ParentArc .t15 .finish

theorem ParentArc.time_step {x y : Parent G} (h : ParentArc x y) : y.time = x.time+1 := by
  cases h <;> rfl

theorem ParentArc.layer_step {x y : Parent G} (h : ParentArc x y) (a b : Nat) :
    y.layer a b = x.layer a b+1 := by cases h <;> simp [Parent.layer] <;> omega

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
variable {p H t : Nat}
abbrev Dir (H : Nat) := Digit 128 H

def atTime (f : Frame p) (j : Nat) : Frame p where
  P := pos f j
  V := f.V
  T := Geo.clock f j

def descendA (hh : 0 < H) (S : Fibres 128 H t) (f : Frame 128) (j : Nat) (k : Fin t) :
    Frame 128 := child f j (zeroDigit hh) (S.pick (zeroDigit hh) k)

def descendB (S : Fibres 128 H t) (f : Frame 128) (g : Dir H) (k : Fin t) :
    Frame 128 := child f 6 g (S.pick g k)

def actual (hh : 0 < H) (S : Fibres 128 H t) :
    (s : Shape) → Frame 128 → Logical (Dir H) t s → Frame 128
  | .leaf _, f, x => atTime f (BasePadded.stage x)
  | .fork _ _, f, .inl x => atTime f x.time
  | .fork A _, f, .inr (.inl (_,k,x)) => actual hh S A (descendA hh S f 2 k) x
  | .fork _ B, f, .inr (.inr (.inl (g,k,x))) => actual hh S B (descendB S f g k) x
  | .fork A _, f, .inr (.inr (.inr (_,k,x))) => actual hh S A (descendA hh S f 10 k) x

def key (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (x : Logical (Dir H) t s) : Place (Dir H) s × Vec 128 × ℤ :=
  (place s x,(actual hh S s f x).P,(actual hh S s f x).T)

abbrev Physical (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :=
  Set.range (key hh S s f)

def physical (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (x : Logical (Dir H) t s) : Physical hh S s f := ⟨key hh S s f x,⟨x,rfl⟩⟩

instance physicalFinite (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    Fintype (Physical hh S s f) :=
  Fintype.ofFinite _

theorem actual_start (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    actual hh S s f (start s) = atTime f 0 := by cases s <;> rfl

theorem actual_finish (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    actual hh S s f (finish s) = atTime f 16 := by cases s <;> rfl

theorem pos_cancel {f g : Frame p} {j : Nat} (hv : f.V = g.V)
    (hp : pos f j = pos g j) : f.P = g.P := by
  unfold pos at hp
  rwa [hv,add_left_inj] at hp

theorem decode_child_initial (hh : 0 < H) {f g : Frame 128} {j : Nat}
    {v w Y Z : Dir H} (hv : (child f j v Y).V = (child g j w Z).V)
    (hp : (child f j v Y).P = (child g j w Z).P) :
    f.P = g.P ∧ f.V = g.V ∧ v = w ∧ Y = Z := by
  have hPos : pos (child f j v Y) 0 = pos (child g j w Z) 0 := by
    rw [child_pos_start,child_pos_start]
    exact hp
  have h := decode_child hh hv hPos
  exact ⟨pos_cancel h.1 h.2.1,h.1,h.2.2⟩

theorem actual_bound (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (q : Nat)
    (f : Frame 128) (hf : Good H q f) (x : Logical (Dir H) t s) :
    let d := q+depth s (place s x)
    (∀ i, 0 ≤ (actual hh S s f x).P i ∧ (actual hh S s f x).P i+R H^d ≤ Q H^d) ∧
    0 ≤ (actual hh S s f x).T ∧ (actual hh S s f x).T+(R H^d)^2 ≤ (R H*Q H)^d := by
  induction s generalizing q f with
  | leaf n =>
    exact ⟨hf.2.1 _ (BasePadded.stage_le x),hf.2.2 _ (BasePadded.stage_le x)⟩
  | fork A B ia ib =>
    rcases x with x|⟨g,k,x⟩|⟨g,k,x⟩|⟨g,k,x⟩
    · have h : x.time ≤ 16 := by cases x <;> simp [Parent.time]
      exact ⟨hf.2.1 _ h,hf.2.2 _ h⟩
    · have h := ia (q+1) (descendA hh S f 2 k) (good_child hh (by decide) hf _ _) x
      simpa only [place,depth,actual,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    · have h := ib (q+1) (descendB S f g k) (good_child hh (by decide) hf _ _) x
      simpa only [place,depth,actual,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    · have h := ia (q+1) (descendA hh S f 10 k) (good_child hh (by decide) hf _ _) x
      simpa only [place,depth,actual,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
variable {G : Type} {t : Nat}

def RawLeaf (b : Bool) (n : Nat) : Type :=
  if b then Matching.Config n × MatrixIn n else Matching.Config n

abbrev Raw (G : Type) (t : Nat) (b : Bool) : Shape → Type
  | .leaf n => RawLeaf b n
  | .fork A B => ((G × Fin t) → Raw G t b A) × ((G × Fin t) → Raw G t b B)

def leafInputArc (n : Nat) : (b : Bool) → RawLeaf b n → BasePadded.Node n → BasePadded.Node n → Bool
  | true,a,x,y => BasePadded.leftArc (leftView a.1 a.2) x y && !BasePadded.publicArc x y
  | false,a,x,y => BasePadded.rightArc (rightView a) x y

theorem base_input_step {n : Nat} {b : Bool} {a : RawLeaf b n} {x y : BasePadded.Node n}
    (h : leafInputArc n b a x y = true) : BasePadded.stage y = BasePadded.stage x+1 := by
  cases b
  · exact BasePadded.arc_step (⟨fun _ => false,fun _ => false,fun _ => false⟩)
      (rightView a) x y (by simp [leafInputArc] at h; simp [h])
  · have he : BasePadded.leftArc (leftView a.1 a.2) x y = true := by
      simp [leafInputArc] at h
      exact h.1
    exact BasePadded.arc_step (leftView a.1 a.2) ⟨fun _ => false,fun _ => false⟩ x y (by simp [he])

theorem base_public_step {n : Nat} {x y : BasePadded.Node n}
    (h : BasePadded.publicArc x y = true) : BasePadded.stage y = BasePadded.stage x+1 := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [BasePadded.publicArc] at h
  · cases x <;> simp [BasePadded.publicArc,BasePadded.stage] at h ⊢
    omega
  · cases y <;> simp [BasePadded.publicArc] at h
  · simp [BasePadded.publicArc,BasePadded.stage] at h ⊢
    omega

inductive Public (G : Type) (t : Nat) : (s : Shape) → Logical G t s → Logical G t s → Prop
  | leaf {n : Nat} {x y : BasePadded.Node n} (h : BasePadded.publicArc x y = true) :
      Public G t (.leaf n) x y
  | parent {A B : Shape} {x y : Parent G} (h : ParentArc x y) :
      Public G t (.fork A B) (.inl x) (.inl y)
  | enterL (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inl (.l1 g)) (.inr (.inl (g,k,start A)))
  | exitL (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inr (.inl (g,k,finish A))) (.inl (.l4 g))
  | enterB (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inl (.l5 g)) (.inr (.inr (.inl (g,k,start B))))
  | exitB (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inr (.inr (.inl (g,k,finish B)))) (.inl (.r8 g))
  | enterR (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inl (.r9 g)) (.inr (.inr (.inr (g,k,start A))))
  | exitR (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inr (.inr (.inr (g,k,finish A)))) (.inl (.r12 g))
  | insideL {A B : Shape} (g : G) (k : Fin t) {x y : Logical G t A} (h : Public G t A x y) :
      Public G t (.fork A B) (.inr (.inl (g,k,x))) (.inr (.inl (g,k,y)))
  | insideB {A B : Shape} (g : G) (k : Fin t) {x y : Logical G t B} (h : Public G t B x y) :
      Public G t (.fork A B) (.inr (.inr (.inl (g,k,x)))) (.inr (.inr (.inl (g,k,y))))
  | insideR {A B : Shape} (g : G) (k : Fin t) {x y : Logical G t A} (h : Public G t A x y) :
      Public G t (.fork A B) (.inr (.inr (.inr (g,k,x)))) (.inr (.inr (.inr (g,k,y))))

inductive Private (G : Type) (t : Nat) (b : Bool) :
    (s : Shape) → Raw G t b s → Logical G t s → Logical G t s → Prop
  | leaf {n : Nat} (a : RawLeaf b n) {x y : BasePadded.Node n} (h : leafInputArc n b a x y = true) :
      Private G t b (.leaf n) a x y
  | insideL {A B : Shape} (a : Raw G t b (.fork A B)) (g : G) (k : Fin t)
      {x y : Logical G t A} (h : Private G t b A (a.1 (g,k)) x y) :
      Private G t b (.fork A B) a (.inr (.inl (g,k,x))) (.inr (.inl (g,k,y)))
  | insideB {A B : Shape} (a : Raw G t b (.fork A B)) (g : G) (k : Fin t)
      {x y : Logical G t B} (h : Private G t b B (a.2 (g,k)) x y) :
      Private G t b (.fork A B) a (.inr (.inr (.inl (g,k,x)))) (.inr (.inr (.inl (g,k,y))))
  | insideR {A B : Shape} (a : Raw G t b (.fork A B)) (g : G) (k : Fin t)
      {x y : Logical G t A} (h : Private G t b A (a.1 (g,k)) x y) :
      Private G t b (.fork A B) a (.inr (.inr (.inr (g,k,x)))) (.inr (.inr (.inr (g,k,y))))

theorem Public.layer_step {s : Shape} {x y : Logical G t s} (he : Public G t s x y) :
    layer s (place s y) = layer s (place s x)+1 := by
  induction he with
  | leaf h => exact base_public_step h
  | parent h => exact h.layer_step _ _
  | enterL | exitL | enterB | exitB | enterR | exitR =>
    simp only [place,layer,Parent.layer,place_start,place_finish,layer_start,layer_finish] <;> omega
  | insideL g k h ih | insideB g k h ih | insideR g k h ih =>
    simp only [place,layer]; omega

theorem Private.layer_step {b : Bool} {s : Shape} {a : Raw G t b s} {x y : Logical G t s}
    (he : Private G t b s a x y) : layer s (place s y) = layer s (place s x)+1 := by
  induction he with
  | leaf a h => exact base_input_step h
  | insideL a g k h ih | insideB a g k h ih | insideR a g k h ih =>
    simp only [place,layer]; omega

def baseKind {n : Nat} (x : BasePadded.Node n) : Option Bool :=
  match x with
  | .inl .src | .inl (.u _) | .inl (.r _) => some true
  | .inl (.l _) | .inl (.v _) => some false
  | _ => none

def kind : (s : Shape) → Place G s → Place G s → Option Bool
  | .leaf _, x, _ => baseKind x
  | .fork A _, .inr (.inl (_,x)), .inr (.inl (_,y)) => kind A x y
  | .fork _ B, .inr (.inr (.inl x)), .inr (.inr (.inl y)) => kind B x y
  | .fork A _, .inr (.inr (.inr (_,x))), .inr (.inr (.inr (_,y))) => kind A x y
  | .fork _ _, _,_ => none

theorem base_public_kind {n : Nat} {x y : BasePadded.Node n} (h : BasePadded.publicArc x y = true) :
    baseKind x = none := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [BasePadded.publicArc] at h
  · cases x <;> simp [BasePadded.publicArc,baseKind,BasePadded.stage] at h ⊢
  · cases y <;> simp [BasePadded.publicArc] at h
  · rfl

theorem base_input_kind {n : Nat} {b : Bool} {a : RawLeaf b n} {x y : BasePadded.Node n}
    (h : leafInputArc n b a x y = true) : baseKind x = some b := by
  cases b <;> rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [leafInputArc,BasePadded.rightArc,FiveLayers.rightArc,baseKind] at h ⊢
  · simp [leafInputArc,BasePadded.rightArc] at h
  · simp [leafInputArc,BasePadded.rightArc] at h
  · simp [leafInputArc,BasePadded.rightArc] at h
  · cases x <;> cases y <;> simp [leafInputArc,BasePadded.leftArc,FiveLayers.leftArc,
      BasePadded.publicArc,baseKind] at h ⊢
  · cases x <;> simp [leafInputArc,BasePadded.leftArc,BasePadded.publicArc] at h
  · cases y <;> simp [leafInputArc,BasePadded.leftArc,BasePadded.publicArc] at h
  · simp [leafInputArc,BasePadded.leftArc] at h

theorem Public.kind {s : Shape} {x y : Logical G t s} (he : Public G t s x y) :
    kind s (place s x) (place s y) = none := by
  induction he with
  | leaf h => exact base_public_kind h
  | parent h => rfl
  | enterL | exitL | enterB | exitB | enterR | exitR => rfl
  | insideL g k h ih | insideB g k h ih | insideR g k h ih => exact ih

theorem Private.kind {b : Bool} {s : Shape} {a : Raw G t b s} {x y : Logical G t s}
    (he : Private G t b s a x y) : kind s (place s x) (place s y) = some b := by
  induction he with
  | leaf a h => exact base_input_kind h
  | insideL a g k h ih | insideB a g k h ih | insideR a g k h ih => exact ih

variable {H : Nat} (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)

def publicArc (x y : Physical hh S s f) : Prop :=
  ∃ a b, Public (Dir H) t s a b ∧ physical hh S s f a = x ∧ physical hh S s f b = y

def inputArc (b : Bool) (a : Raw (Dir H) t b s) (x y : Physical hh S s f) : Prop :=
  ∃ u v, Private (Dir H) t b s a u v ∧ physical hh S s f u = x ∧ physical hh S s f v = y

def leftArc (a : Raw (Dir H) t true s) (x y : Physical hh S s f) : Prop :=
  publicArc hh S s f x y ∨ inputArc hh S s f true a x y

def rightArc (b : Raw (Dir H) t false s) (x y : Physical hh S s f) : Prop :=
  inputArc hh S s f false b x y

def arc (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (x y : Physical hh S s f) : Prop :=
  leftArc hh S s f a x y ∨ rightArc hh S s f b x y

theorem public_kind {x y : Physical hh S s f} (h : publicArc hh S s f x y) :
    kind s x.val.1 y.val.1 = none := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  exact h.kind

theorem input_kind {b : Bool} {a : Raw (Dir H) t b s} {x y : Physical hh S s f}
    (h : inputArc hh S s f b a x y) : kind s x.val.1 y.val.1 = some b := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  exact h.kind

theorem ownership (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x y : Physical hh S s f) (hl : leftArc hh S s f a x y) (hr : rightArc hh S s f b x y) :
    False := by
  have hR := input_kind hh S s f hr
  rcases hl with h|h
  · have hL := public_kind hh S s f h
    rw [hR] at hL
    contradiction
  · have hL := input_kind hh S s f h
    rw [hR] at hL
    contradiction

theorem arc_layer (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x y : Physical hh S s f) (he : arc hh S s f a b x y) :
    layer s y.val.1 = layer s x.val.1+1 := by
  rcases he with (⟨u,v,h,rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩)|⟨u,v,h,rfl,rfl⟩
  · exact h.layer_step
  · exact h.layer_step
  · exact h.layer_step

theorem no_loop (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x : Physical hh S s f) : ¬ arc hh S s f a b x x := by
  intro h
  have := arc_layer hh S s f a b x x h
  omega

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
open scoped BigOperators Classical
variable {H t : Nat}

def rn (H : Nat) : Nat := 65536*H
def qn (H : Nat) : Nat := 16*rn H
def F (H : Nat) : Nat := qn H^128 * (rn H*qn H)
def d (H : Nat) : Nat := H^128

theorem R_cast (H : Nat) : R H = (rn H:ℤ) := by simp [R,rn]
theorem Q_cast (H : Nat) : Q H = (qn H:ℤ) := by simp [Q,qn,R_cast]

abbrev Box (H q : Nat) := (Fin 128 → Fin (qn H^q)) × Fin ((rn H*qn H)^q)

theorem card_box (H q : Nat) : Fintype.card (Box H q) = F H^q := by
  simp [Box,F,mul_pow,← pow_mul,Nat.mul_comm q 128]

def boxOf (H q : Nat) (P : Vec 128) (T : ℤ)
    (hP : ∀ i, 0 ≤ P i ∧ P i < Q H^q) (hT : 0 ≤ T ∧ T < (R H*Q H)^q) : Box H q :=
  (fun i => ⟨(P i).toNat, by
    have h := (hP i).2
    rw [Q_cast,← Nat.cast_pow] at h
    have he := Int.toNat_of_nonneg (hP i).1
    exact_mod_cast (show ((P i).toNat:ℤ) < ((qn H^q:Nat):ℤ) by rwa [he])⟩,
    ⟨T.toNat, by
      have h := hT.2
      rw [R_cast,Q_cast,← Nat.cast_mul,← Nat.cast_pow] at h
      have he := Int.toNat_of_nonneg hT.1
      exact_mod_cast (show (T.toNat:ℤ) < (((rn H*qn H)^q:Nat):ℤ) by rwa [he])⟩)

theorem boxOf_injective {q : Nat} {P P' : Vec 128} {T T' : ℤ}
    (hP : ∀ i, 0 ≤ P i ∧ P i < Q H^q) (hT : 0 ≤ T ∧ T < (R H*Q H)^q)
    (hP' : ∀ i, 0 ≤ P' i ∧ P' i < Q H^q) (hT' : 0 ≤ T' ∧ T' < (R H*Q H)^q)
    (h : boxOf H q P T hP hT = boxOf H q P' T' hP' hT') : P = P' ∧ T = T' := by
  constructor
  · funext i
    have he := congrArg (fun v : Box H q => (v.1 i).val) h
    have he' := congrArg (fun n : Nat => (n:ℤ)) he
    change ((P i).toNat:ℤ) = ((P' i).toNat:ℤ) at he'
    rwa [Int.toNat_of_nonneg (hP i).1,Int.toNat_of_nonneg (hP' i).1] at he'
  · have he := congrArg (fun v : Box H q => v.2.val) h
    have he' := congrArg (fun n : Nat => (n:ℤ)) he
    change (T.toNat:ℤ) = (T'.toNat:ℤ) at he'
    rwa [Int.toNat_of_nonneg hT.1,Int.toNat_of_nonneg hT'.1] at he'

def weight (H : Nat) (s : Shape) (q : Nat) : Nat :=
  ∑ x : Place (Dir H) s, F H^(q+depth s x)

theorem actual_strict_bound (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) (x : Physical hh S s f) :
    let j := q+depth s x.val.1
    (∀ i, 0 ≤ x.val.2.1 i ∧ x.val.2.1 i < Q H^j) ∧
    0 ≤ x.val.2.2 ∧ x.val.2.2 < (R H*Q H)^j := by
  obtain ⟨x,⟨v,rfl⟩⟩ := x
  change (∀ i, 0 ≤ (actual hh S s f v).P i ∧ (actual hh S s f v).P i < Q H^(q+depth s (place s v))) ∧
    0 ≤ (actual hh S s f v).T ∧ (actual hh S s f v).T < (R H*Q H)^(q+depth s (place s v))
  have hb := actual_bound hh S s q f hf v
  dsimp only at hb
  have hr : 0 < R H^(q+depth s (place s v)) := pow_pos (R_pos hh) _
  exact ⟨fun i => ⟨(hb.1 i).1, by linarith [(hb.1 i).2]⟩,
    hb.2.1, by nlinarith [hb.2.2]⟩

def physicalBox (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) (x : Physical hh S s f) :
    Σ a : Place (Dir H) s, Box H (q+depth s a) :=
  ⟨x.val.1,boxOf H _ x.val.2.1 x.val.2.2
    (actual_strict_bound hh S s f q hf x).1 (actual_strict_bound hh S s f q hf x).2⟩

theorem physicalBox_injective (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) : Function.Injective (physicalBox hh S s f q hf) := by
  rintro ⟨⟨a,P,T⟩,ha⟩ ⟨⟨b,P',T'⟩,hb⟩ h
  have he := congrArg Sigma.fst h
  change a = b at he
  subst b
  have hs := Sigma.mk.inj_iff.mp h
  have hbox : boxOf H (q+depth s a) P T _ _ = boxOf H (q+depth s a) P' T' _ _ := eq_of_heq hs.2
  have he' := boxOf_injective _ _ _ _ hbox
  rcases he' with ⟨rfl,rfl⟩
  rfl

theorem physical_card (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) : Fintype.card (Physical hh S s f) ≤ weight H s q := by
  have h := Fintype.card_le_of_injective _ (physicalBox_injective hh S s f q hf)
  rw [Fintype.card_sigma] at h
  simpa only [weight,card_box] using h

theorem weight_leaf (H n q : Nat) : weight H (.leaf n) q = (4*n+13)*F H^q := by
  unfold weight
  change (∑ _ : BasePadded.Node n, F H^q) = _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_congr (BasePadded.label n)]
  simp

theorem parent_card_le (hh : 0 < H) : Fintype.card (Parent (Dir H)) ≤ 17*d H := by
  let code : Parent (Dir H) → Fin 17 × Dir H := fun x =>
    (⟨x.time,by cases x <;> simp [Parent.time]⟩,match x with
    | .l1 g | .l4 g | .l5 g | .r8 g | .r9 g | .r12 g => g
    | _ => zeroDigit hh)
  have hinj : Function.Injective code := by
    intro x y he
    have ht := congrArg (fun w : Fin 17 × Dir H => w.1.val) he
    have hg := congrArg Prod.snd he
    change x.time = y.time at ht
    cases x <;> cases y <;> simp [Parent.time,code] at ht hg ⊢
    all_goals exact hg
  simpa [Dir,digit_card,d] using Fintype.card_le_of_injective code hinj

theorem weight_fork (H : Nat) (A B : Shape) (q : Nat) :
    weight H (.fork A B) q =
      Fintype.card (Parent (Dir H))*F H^q +
        (d H*weight H A (q+1)+weight H B (q+1)+d H*weight H A (q+1)) := by
  unfold weight
  change ∑ x : Parent (Dir H) ⊕ ((Dir H × Place (Dir H) A) ⊕
    (Place (Dir H) B ⊕ (Dir H × Place (Dir H) A))), F H^(q+depth (.fork A B) x) = _
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,depth,Nat.add_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Dir,digit_card,d,Nat.add_assoc,Nat.add_comm]
  simp only [Nat.cast_id]

def Fits (H : Nat) : Shape → Nat → Prop
  | .leaf n,W => 4*n+13 ≤ W
  | .fork A B,W => 32*d H ≤ W ∧ Fits H A (W/(64*d H*F H)) ∧ Fits H B (W/(64*F H))

theorem budget_arith (d F W : Nat) (hW : 32*d ≤ W) :
    17*d + F*(2*d*(W/(64*d*F)) + W/(64*F)) ≤ W := by
  have ha := Nat.div_mul_le_self W (64*d*F)
  have hb := Nat.div_mul_le_self W (64*F)
  have ha' : 64*(F*d*(W/(64*d*F))) ≤ W := by
    convert ha using 1 <;> ring
  have hb' : 64*(F*(W/(64*F))) ≤ W := by
    convert hb using 1 <;> ring
  have hc : F*(2*d*(W/(64*d*F)) + W/(64*F)) =
      2*(F*d*(W/(64*d*F))) + F*(W/(64*F)) := by ring
  rw [hc]
  omega

theorem weight_budget (hh : 0 < H) (s : Shape) (q W : Nat) (hf : Fits H s W) :
    weight H s q ≤ F H^q * W := by
  induction s generalizing q W with
  | leaf n =>
    rw [weight_leaf,mul_comm (4*n+13)]
    exact Nat.mul_le_mul_left _ hf
  | fork A B ia ib =>
    obtain ⟨hW,hA,hB⟩ := hf
    have hpa := Nat.mul_le_mul_right (F H^q) (parent_card_le hh)
    have ha := Nat.mul_le_mul_left (d H) (ia (q+1) _ hA)
    have hb := ib (q+1) _ hB
    rw [weight_fork]
    calc
      _ ≤ 17*d H*F H^q + (d H*(F H^(q+1)*(W/(64*d H*F H)))+
        F H^(q+1)*(W/(64*F H))+d H*(F H^(q+1)*(W/(64*d H*F H)))) := by omega
      _ = F H^q*(17*d H+F H*(2*d H*(W/(64*d H*F H))+W/(64*F H))) := by
        rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (budget_arith _ _ _ hW)

theorem fits_leaf_budget (H W : Nat) (h : 26 ≤ W) : Fits H (.leaf (W/8)) W := by
  change 4*(W/8)+13 ≤ W
  omega

theorem lemma8_root (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat)
    (hf : Fits H s W) : Fintype.card (Physical hh S s (root 128)) ≤ W := by
  have h := (physical_card hh S s (root 128) 0 (good_root H)).trans (weight_budget hh s 0 W hf)
  simpa using h

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical
variable {H t : Nat}

def label (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    Physical hh S s f ≃ Fin (Fintype.card (Physical hh S s f)) :=
  Fintype.equivFin _

def embed (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W) :
    Physical hh S s (root 128) ↪ Fin W :=
  (label hh S s (root 128)).toEmbedding.trans (Fin.castLEEmb (lemma8_root hh S s W hW))

variable (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)

def graphOf (e : Physical hh S s (root 128) → Physical hh S s (root 128) → Prop) : Graph W :=
  fun i j => decide (∃ x y, e x y ∧ embed hh S s W hW x = i ∧ embed hh S s W hW y = j)

theorem graph_on (e : Physical hh S s (root 128) → Physical hh S s (root 128) → Prop)
    (x y : Physical hh S s (root 128)) :
    graphOf hh S s W hW e (embed hh S s W hW x) (embed hh S s W hW y) = true ↔ e x y := by
  simp only [graphOf,decide_eq_true_eq,(embed hh S s W hW).injective.eq_iff]
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨x,y,h,rfl,rfl⟩

def graph (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) : Graph W :=
  graphOf hh S s W hW (arc hh S s (root 128) a b)

def aliceEdges (a : Raw (Dir H) t true s) : List (Fin W × Fin W) :=
  arcList (graphOf hh S s W hW (leftArc hh S s (root 128) a))

def bobEdges (b : Raw (Dir H) t false s) : List (Fin W × Fin W) :=
  arcList (graphOf hh S s W hW (rightArc hh S s (root 128) b))

theorem graph_simple (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (i : Fin W) :
    graph hh S s W hW a b i i = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨x,y,h,hx,hy⟩ := of_decide_eq_true he
  have he := (embed hh S s W hW).injective (hx.trans hy.symm)
  subst y
  exact no_loop hh S s (root 128) a b x h

theorem local_order (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) :
    (aliceEdges hh S s W hW a ++ bobEdges hh S s W hW b).Perm
      (arcList (graph hh S s W hW a b)) := by
  refine arcList_split (nodup_arcList _) (nodup_arcList _) ?_ ?_
  · rintro ⟨i,j⟩ hl hr
    obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true (mem_arcList.mp hl)
    obtain ⟨u,v,hu,hi',hj'⟩ := of_decide_eq_true (mem_arcList.mp hr)
    have h1 := (embed hh S s W hW).injective (hi.trans hi'.symm)
    have h2 := (embed hh S s W hW).injective (hj.trans hj'.symm)
    subst u
    subst v
    exact ownership hh S s (root 128) a b x y hx hu
  · intro i j
    constructor
    · intro h
      obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true h
      rcases hx with h|h
      · exact Or.inl (mem_arcList.mpr (decide_eq_true ⟨x,y,h,hi,hj⟩))
      · exact Or.inr (mem_arcList.mpr (decide_eq_true ⟨x,y,h,hi,hj⟩))
    · rintro (h|h)
      · obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true (mem_arcList.mp h)
        exact decide_eq_true ⟨x,y,Or.inl hx,hi,hj⟩
      · obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true (mem_arcList.mp h)
        exact decide_eq_true ⟨x,y,Or.inr hx,hi,hj⟩

end
end Reach285.RecGraph
end

section

namespace Reach285

theorem virtual_step_arith {x z E : Int} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : 48*x - 1 - 2*z ≤ 100*E) : 40*x - 4*z ≤ 100*E := by
  omega

theorem coarse_step_arith {A B D E : Int} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 40*A + 90*B ≤ 100*E) (hd : D ≤ 2*(3*A+13*B)) :
    D ≤ 32*E ∧ (E = 0 → A = 0 ∧ B = 0) := by
  omega

end Reach285
end

section

namespace Reach285.Geo
noncomputable section
open scoped BigOperators
variable {p H : Nat}

def energy (b : ℤ) (V P T : Vec p) (dt : ℤ) : ℤ :=
  b*sq V - 2*ip V (T-P) + dt

theorem energy_add (b c : ℤ) (V P M T : Vec p) (dt du : ℤ) :
    energy b V P M dt + energy c V M T du = energy (b+c) V P T (dt+du) := by
  simp only [energy,ip_sub_right]; ring

theorem ordinary_energy (V W P : Vec p) :
    energy 1 V P (P+W) (sq W) = sq (W-V) := by
  simp only [energy,ip_sub_right,ip_add_right,sq_sub,ip_symm W V]
  ring

theorem sq_sum_le {n : Nat} (e : Fin n → Vec p) :
    sq (∑ j, e j) ≤ (n:ℤ)*∑ j, sq (e j) := by
  unfold sq ip
  simp only [Finset.sum_apply]
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1:ℤ)) (fun j => e j i)
  rw [← Finset.mul_sum]
  simpa [pow_two] using h

theorem sq_add_bound (x y : Vec p) : sq (x+y) ≤ 2*(sq x+sq y) := by
  rw [sq_add]
  have h := sq_nonneg (x-y)
  rw [sq_sub] at h
  linarith

theorem sq_sum_zero {n : Nat} (e : Fin n → Vec p) (h : ∑ i, sq (e i) = 0) :
    ∀ i, e i = 0 := by
  intro i
  apply (sq_zero _).mp
  exact le_antisymm ((Finset.single_le_sum (f := fun i => sq (e i))
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h) (sq_nonneg _)

theorem coarse_bound (a : Fin 3 → Vec p) (b : Fin 13 → Vec p) (E : ℤ)
    (h : 40*(∑ i, sq (a i)) + 90*(∑ i, sq (b i)) ≤ 100*E) :
    sq ((∑ i, a i)+(∑ i, b i)) ≤ 32*E ∧
      (E = 0 → (∀ i, a i = 0) ∧ (∀ i, b i = 0)) := by
  have hA := sq_sum_le a
  have hB := sq_sum_le b
  have hAB := sq_add_bound (∑ i, a i) (∑ i, b i)
  have hD : sq ((∑ i, a i)+(∑ i, b i)) ≤ 2*(3*(∑ i, sq (a i))+13*(∑ i, sq (b i))) := by
    norm_num at hA hB
    linarith
  have h0 := Reach285.coarse_step_arith
    (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))
    (Finset.sum_nonneg (fun i _ => sq_nonneg (b i))) h hD
  exact ⟨h0.1,fun he => ⟨sq_sum_zero a (h0.2 he).1,sq_sum_zero b (h0.2 he).2⟩⟩

structure Ends (p H : Nat) where
  PL : Vec p
  PR : Vec p
  TL : ℤ
  TR : ℤ
  VL : Vec p
  VR : Vec p
  YL : Digit p H
  YR' : Digit p H
  vR : Digit p H

namespace Ends
variable (a : Ends p H)

def YR : Vec p := vec a.YR' + scale 16 (vec a.vR)
def childL : Vec p := scale (Q H) a.PL + vec a.YL
def childR : Vec p := scale (Q H) a.PR + a.YR
def timeL : ℤ := R H*Q H*a.TL+2*R H*ip a.VL (vec a.YL)
def timeR : ℤ := R H*Q H*a.TR+2*R H*ip a.VR a.YR+16*sq (vec a.vR)
def err (V : Vec p) : Vec p := a.PR-a.PL-V
def Z (V : Vec p) : ℤ := sq (a.VL-V)+sq (a.VR-V)
def J (V : Vec p) : ℤ := ip (a.VR-V) a.YR-ip (a.VL-V) (vec a.YL)
def parentE (V : Vec p) : ℤ := energy 1 V a.PL a.PR (a.TR-a.TL)
def childE (W : Vec p) : ℤ := energy 16 W a.childL a.childR (a.timeR-a.timeL)

theorem equation9 (V v : Vec p) :
    R H*Q H*a.parentE V =
      a.childE (scale (R H) V+v) +
        2*ip v (scale (Q H) (a.err V)+a.YR-vec a.YL) -
        16*(sq v+sq (vec a.vR))-2*R H*a.J V := by
  simp only [parentE,childE,energy,childL,childR,timeL,timeR,err,J,
    sq_add,sq_scale,ip_add_left,ip_add_right,ip_sub_left,ip_sub_right,
    ip_scale_left,ip_scale_right,Q]
  rw [ip_symm v V]
  ring

theorem child_error (V v : Vec p) :
    a.childR-a.childL-scale 16 (scale (R H) V+v) =
      scale (Q H) (a.err V)+a.YR-vec a.YL-scale 16 v := by
  funext i
  simp [childL,childR,err,scale,Q]
  ring

theorem YR_range (i : Fin p) : 0 ≤ a.YR i ∧ a.YR i ≤ 17*(H:ℤ) := by
  have h1 := digit_range a.YR' i
  have h2 := digit_range a.vR i
  simp [YR,scale]
  omega

theorem smallYL (i : Fin p) : 100*|vec a.YL i| ≤ Q H := by
  rw [abs_of_nonneg (digit_range _ _).1]
  have := digit_range a.YL i
  unfold Q R
  omega

theorem smallYR (i : Fin p) : 100*|a.YR i| ≤ Q H := by
  rw [abs_of_nonneg (a.YR_range i).1]
  have := a.YR_range i
  unfold Q R
  omega

theorem abs_le_square (x : ℤ) : |x| ≤ x*x := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h]
    by_cases he : x = 0
    · simp [he]
    · have : 1 ≤ x := by omega
      nlinarith
  · rw [abs_of_neg h]
    have : x ≤ -1 := by omega
    nlinarith

theorem cross_bound (V : Vec p) : 100*|a.J V| ≤ Q H*a.Z V := by
  have one_side (h Y : Vec p) (hy : ∀ i, 100*|Y i| ≤ Q H) :
      100*|ip h Y| ≤ Q H*sq h := by
    unfold ip sq
    have h1 := Finset.abs_sum_le_sum_abs (f := fun i => h i*Y i) (Finset.univ : Finset (Fin p))
    calc
      _ ≤ 100*(∑ i, |h i*Y i|) := by linarith
      _ = ∑ i, |h i| *(100*|Y i|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]; ring
      _ ≤ ∑ i, Q H*(h i*h i) := by
        apply Finset.sum_le_sum
        intro i _
        have hQ : 0 ≤ Q H := by unfold Q R; positivity
        calc
          _ ≤ |h i| *Q H := mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
          _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (abs_le_square (h i)) hQ
      _ = _ := by unfold ip; rw [Finset.mul_sum]
  have hL := one_side (a.VL-V) (vec a.YL) a.smallYL
  have hR := one_side (a.VR-V) a.YR a.smallYR
  have hab := abs_sub_le (ip (a.VR-V) a.YR) 0 (ip (a.VL-V) (vec a.YL))
  simp only [sub_zero,zero_sub,abs_neg] at hab
  unfold J Z
  nlinarith

theorem square_error_bound (V : Vec p) :
    96*(Q H)^2*sq (a.err V) ≤
      100*sq (scale (Q H) (a.err V)+a.YR-vec a.YL) := by
  unfold sq ip
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,scale]
  let e := a.err V i
  let z := a.YR i-vec a.YL i
  have hEq : Q H*a.err V i+a.YR i-vec a.YL i = Q H*e+z := by dsimp [e,z]; ring
  rw [hEq]
  change 96*(Q H)^2*(e*e) ≤ 100*((Q H*e+z)*(Q H*e+z))
  have hQ : 0 ≤ Q H := by unfold Q R; positivity
  have hz : 100*|z| ≤ 2*Q H := by
    have h := abs_sub_le (a.YR i) 0 (vec a.YL i)
    simp only [sub_zero,zero_sub,abs_neg] at h
    dsimp [z]
    linarith [a.smallYR i,a.smallYL i]
  have he := abs_le_square e
  have hcross : -(2*Q H*(e*e)) ≤ 100*e*z := by
    calc
      _ ≤ -(2*Q H*|e|) := by nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*Q H by omega)]
      _ ≤ -(100*|e| * |z|) := by nlinarith [mul_le_mul_of_nonneg_right hz (abs_nonneg e)]
      _ = -(100*|e*z|) := by rw [abs_mul]; ring
      _ ≤ _ := by linarith [neg_abs_le (e*z)]
  nlinarith [mul_le_mul_of_nonneg_left hcross hQ, mul_self_nonneg z]

theorem small_direction_energy (hp : p ≤ 128) :
    100*16*sq (vec a.vR) ≤ R H*Q H := by
  have hsq : sq (vec a.vR) ≤ (p:ℤ)*(H:ℤ)^2 := by
    unfold sq ip
    calc
      _ ≤ ∑ _ : Fin p, (H:ℤ)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := digit_range a.vR i
        nlinarith [mul_le_mul (le_of_lt hi.2) (le_of_lt hi.2) hi.1 (Int.natCast_nonneg H)]
      _ = _ := by simp
  have hn : (p:ℤ) ≤ 128 := by exact_mod_cast hp
  have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ (H:ℤ)^2 by positivity)
  unfold Q R
  nlinarith

theorem virtual_step (hh : 0 < H) (hp : p ≤ 128) (V : Vec p)
    (hchild : sq (a.childR-a.childL-scale 16 (scale (R H) V)) ≤
      32*a.childE (scale (R H) V)) :
    40*sq (a.err V)-4*a.Z V ≤ 100*a.parentE V := by
  have hr := R_pos hh
  have hq := Q_pos hh
  have h := a.equation9 V 0
  have hz : scale (R H) V + (0:Vec p) = scale (R H) V := add_zero _
  rw [hz] at h
  simp only [ip_zero_left,mul_zero,add_zero,sq,zero_add] at h
  change R H*Q H*a.parentE V =
      a.childE (scale (R H) V)-16*sq (vec a.vR)-2*R H*a.J V at h
  have hce := a.child_error V 0
  have hz' : scale 16 (0:Vec p) = 0 := by funext i; simp [scale]
  rw [hz,hz',sub_zero] at hce
  rw [hce] at hchild
  have hsq := a.square_error_bound V
  have hJ := a.cross_bound V
  have hJ' : 100*a.J V ≤ Q H*a.Z V := by linarith [le_abs_self (a.J V)]
  have hJmul := mul_le_mul_of_nonneg_left hJ' hr.le
  have hdir := a.small_direction_energy hp
  have hbound : R H*Q H*(48*sq (a.err V)-1-2*a.Z V) ≤
      R H*Q H*(100*a.parentE V) := by
    simp only [Q] at hchild hsq hJmul hdir h ⊢
    nlinarith only [hchild,hsq,hJmul,hdir,h]
  have hpos : 0 < R H*Q H := mul_pos hr hq
  exact Reach285.virtual_step_arith (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    ((mul_le_mul_iff_of_pos_left hpos).mp hbound)

theorem same_candidate (_hh : 0 < H) (V : Vec p) (he : a.err V = 0)
    (hl : a.VL = V) (hr : a.VR = V) (hparent : a.parentE V = 0)
    (hfibre : ip (vec a.vR) (vec a.YR') = ip (vec a.vR) (vec a.YL))
    (hchild : sq (a.childR-a.childL-scale 16 (scale (R H) V+vec a.vR)) ≤
      32*a.childE (scale (R H) V+vec a.vR)) :
    a.childE (scale (R H) V+vec a.vR) = 0 ∧ a.YR' = a.YL := by
  have hJ : a.J V = 0 := by simp [J,hl,hr,ip_zero_left]
  have hscale : scale (Q H) (0:Vec p) = 0 := by funext i; simp [scale]
  have hip : ip (vec a.vR) (scale (Q H) (a.err V)+a.YR-vec a.YL) =
      16*sq (vec a.vR) := by
    rw [he,hscale,zero_add,YR,ip_sub_right,ip_add_right,ip_scale_right,hfibre]
    unfold sq; ring
  have h := a.equation9 V (vec a.vR)
  rw [hparent,mul_zero,hip,hJ,mul_zero] at h
  have hE : a.childE (scale (R H) V+vec a.vR) = 0 := by linarith
  have hce := a.child_error V (vec a.vR)
  rw [he,hscale,zero_add,YR] at hce
  have hdiff : scale (Q H) (a.err V)+a.YR-vec a.YL-scale 16 (vec a.vR) =
      vec a.YR'-vec a.YL := by
    rw [he,hscale,zero_add,YR]
    abel
  rw [a.child_error,hdiff,hE,mul_zero] at hchild
  have hzero : sq (vec a.YR'-vec a.YL) = 0 := le_antisymm hchild (sq_nonneg _)
  exact ⟨hE,vec_injective (sub_eq_zero.mp ((sq_zero _).mp hzero))⟩

end Ends
end
end Reach285.Geo
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat}

abbrev Key (H : Nat) (s : Shape) := Place (Dir H) s × Vec 128 × ℤ

def atPlace (s : Shape) (x : Place (Dir H) s) (f : Frame 128) : Key H s :=
  (x,pos f (time s x),Geo.clock f (time s x))

def parentPoint {A B : Shape} (x : Parent (Dir H)) (f : Frame 128) : Key H (.fork A B) :=
  atPlace (.fork A B) (.inl x) f

def liftL {A B : Shape} (g : Dir H) (x : Key H A) : Key H (.fork A B) :=
  (.inr (.inl (g,x.1)),x.2)

def liftB {A B : Shape} (x : Key H B) : Key H (.fork A B) :=
  (.inr (.inr (.inl x.1)),x.2)

def liftR {A B : Shape} (g : Dir H) (x : Key H A) : Key H (.fork A B) :=
  (.inr (.inr (.inr (g,x.1))),x.2)

def startKey (s : Shape) (f : Frame 128) : Key H s := atPlace s (firstPlace s) f
def finishKey (s : Shape) (f : Frame 128) : Key H s := atPlace s (lastPlace s) f

theorem key_start (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    key hh S s f (start s) = (startKey s f : Key H s) := by
  simp [key,actual_start,atTime,startKey,atPlace,place_start,time_start]

theorem key_finish (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    key hh S s f (finish s) = (finishKey s f : Key H s) := by
  simp [key,actual_finish,atTime,finishKey,atPlace,place_finish,time_finish]

inductive Step (hh : 0 < H) (S : Fibres 128 H t) : (s : Shape) → Key H s → Key H s → Prop
  | leaf {n : Nat} (x y : BasePadded.Node n) (f : Frame 128)
      (h : BasePadded.stage y = BasePadded.stage x+1) :
      Step hh S (.leaf n) (atPlace (.leaf n) x f) (atPlace (.leaf n) y f)
  | parent {A B : Shape} {x y : Parent (Dir H)} (f : Frame 128) (h : ParentArc x y) :
      Step hh S (.fork A B) (parentPoint x f) (parentPoint y f)
  | enterL (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (parentPoint (.l1 g) f)
        (liftL g (startKey A (descendA hh S f 2 k)))
  | exitL (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (liftL g (finishKey A (descendA hh S f 2 k)))
        (parentPoint (.l4 g) f)
  | enterB (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (parentPoint (.l5 g) f)
        (liftB (startKey B (descendB S f g k)))
  | exitB (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (liftB (finishKey B (descendB S f g k)))
        (parentPoint (.r8 g) f)
  | enterR (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (parentPoint (.r9 g) f)
        (liftR g (startKey A (descendA hh S f 10 k)))
  | exitR (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (liftR g (finishKey A (descendA hh S f 10 k)))
        (parentPoint (.r12 g) f)
  | insideL {A B : Shape} (g : Dir H) {x y : Key H A} (h : Step hh S A x y) :
      Step hh S (.fork A B) (liftL g x) (liftL g y)
  | insideB {A B : Shape} {x y : Key H B} (h : Step hh S B x y) :
      Step hh S (.fork A B) (liftB x) (liftB y)
  | insideR {A B : Shape} (g : Dir H) {x y : Key H A} (h : Step hh S A x y) :
      Step hh S (.fork A B) (liftR g x) (liftR g y)

theorem Public.step (hh : 0 < H) (S : Fibres 128 H t) {s : Shape}
    {x y : Logical (Dir H) t s} (h : Public (Dir H) t s x y) (f : Frame 128) :
    Step hh S s (key hh S s f x) (key hh S s f y) := by
  induction h generalizing f with
  | leaf h => exact Step.leaf _ _ _ (base_public_step h)
  | parent h => exact Step.parent f h
  | enterL A B g k =>
    have he := Step.enterL (hh := hh) (S := S) A B g k f
    rw [← key_start hh S] at he
    exact he
  | exitL A B g k =>
    have he := Step.exitL (hh := hh) (S := S) A B g k f
    rw [← key_finish hh S] at he
    exact he
  | enterB A B g k =>
    have he := Step.enterB (hh := hh) (S := S) A B g k f
    rw [← key_start hh S] at he
    exact he
  | exitB A B g k =>
    have he := Step.exitB (hh := hh) (S := S) A B g k f
    rw [← key_finish hh S] at he
    exact he
  | enterR A B g k =>
    have he := Step.enterR (hh := hh) (S := S) A B g k f
    rw [← key_start hh S] at he
    exact he
  | exitR A B g k =>
    have he := Step.exitR (hh := hh) (S := S) A B g k f
    rw [← key_finish hh S] at he
    exact he
  | insideL g k h ih => exact Step.insideL g (ih _)
  | insideB g k h ih => exact Step.insideB (ih _)
  | insideR g k h ih => exact Step.insideR g (ih _)

theorem Private.step (hh : 0 < H) (S : Fibres 128 H t) {b : Bool} {s : Shape}
    {a : Raw (Dir H) t b s} {x y : Logical (Dir H) t s}
    (h : Private (Dir H) t b s a x y) (f : Frame 128) :
    Step hh S s (key hh S s f x) (key hh S s f y) := by
  induction h generalizing f with
  | leaf a h => exact Step.leaf _ _ _ (base_input_step h)
  | insideL a g k h ih => exact Step.insideL g (ih _)
  | insideB a g k h ih => exact Step.insideB (ih _)
  | insideR a g k h ih => exact Step.insideR g (ih _)

theorem arc_step (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x y : Physical hh S s f) (h : arc hh S s f a b x y) : Step hh S s x.val y.val := by
  rcases h with (⟨u,v,h,rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩)|⟨u,v,h,rfl,rfl⟩
  · exact h.step hh S f
  · exact h.step hh S f
  · exact h.step hh S f

theorem Step.layer_step {hh : 0 < H} {S : Fibres 128 H t} {s : Shape} {x y : Key H s}
    (h : Step hh S s x y) : layer s y.1 = layer s x.1+1 := by
  induction h with
  | leaf x y f he => exact he
  | parent f he => exact he.layer_step _ _
  | enterL | exitL | enterB | exitB | enterR | exitR =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] <;> omega
  | insideL g he ih | insideB he ih | insideR g he ih =>
    simp only [liftL,liftB,liftR,layer]; omega

structure Trace (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) where
  run : Nat → Key H s
  layers : ∀ i ≤ length s, layer s (run i).1 = i
  steps : ∀ i < length s, Step hh S s (run i) (run (i+1))

def projL {A B : Shape} (x : Key H (.fork A B)) : Key H A :=
  (match x.1 with | .inr (.inl (_,p)) => p | _ => firstPlace A,x.2)

def projB {A B : Shape} (x : Key H (.fork A B)) : Key H B :=
  (match x.1 with | .inr (.inr (.inl p)) => p | _ => firstPlace B,x.2)

def projR {A B : Shape} (x : Key H (.fork A B)) : Key H A :=
  (match x.1 with | .inr (.inr (.inr (_,p))) => p | _ => firstPlace A,x.2)

theorem projL_layer {A B : Shape} (x : Key H (.fork A B))
    (h1 : 2 ≤ layer (.fork A B) x.1) (h2 : layer (.fork A B) x.1 ≤ length A+2) :
    layer A (projL x).1+2 = layer (.fork A B) x.1 := by
  rcases x with ⟨x,P,T⟩
  rcases x with x|⟨g,x⟩|x|⟨g,x⟩
  · cases x <;> simp [layer,Parent.layer] at h1 h2 <;> omega
  · simp [layer,projL]; omega
  · simp [layer] at h2; omega
  · simp [layer] at h2; omega

theorem projB_layer {A B : Shape} (x : Key H (.fork A B))
    (h1 : length A+5 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 ≤ length A+5+length B) :
    layer B (projB x).1+(length A+5) = layer (.fork A B) x.1 := by
  rcases x with ⟨x,P,T⟩
  rcases x with x|⟨g,x⟩|x|⟨g,x⟩
  · cases x <;> simp [layer,Parent.layer] at h1 h2 <;> omega
  · have := layer_le A x
    simp [layer] at h1; omega
  · simp [layer,projB]; omega
  · simp [layer] at h2; omega

theorem projR_layer {A B : Shape} (x : Key H (.fork A B))
    (h1 : length A+length B+8 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 ≤ length A+length B+8+length A) :
    layer A (projR x).1+(length A+length B+8) = layer (.fork A B) x.1 := by
  rcases x with ⟨x,P,T⟩
  rcases x with x|⟨g,x⟩|x|⟨g,x⟩
  · cases x <;> simp [layer,Parent.layer] at h1 h2 <;> omega
  · have := layer_le A x
    simp [layer] at h1; omega
  · have := layer_le B x
    simp [layer] at h1; omega
  · simp [layer,projR]; omega

theorem Step.projectL {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y)
    (h1 : 2 ≤ layer (.fork A B) x.1) (h2 : layer (.fork A B) x.1 < length A+2) :
    Step hh S A (projL x) (projL y) := by
  cases h with
  | insideL g h => exact h
  | parent f he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2
    omega

theorem Step.projectB {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y)
    (h1 : length A+5 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+5+length B) :
    Step hh S B (projB x) (projB y) := by
  cases h with
  | insideB h => exact h
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | parent f he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2
    omega

theorem Step.projectR {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y)
    (h1 : length A+length B+8 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+length B+8+length A) :
    Step hh S A (projR x) (projR y) := by
  cases h with
  | insideR g h => exact h
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | insideB h =>
    rename_i x y
    have := layer_le B x.1
    simp [liftB,layer] at h1
    omega
  | parent f he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2
    omega

variable {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

def Trace.left (tr : Trace hh S (.fork A B)) : Trace hh S A where
  run i := projL (tr.run (2+i))
  layers i hi := by
    have h := tr.layers (2+i) (by simp [length]; omega)
    have he := projL_layer (tr.run (2+i)) (by omega) (by omega)
    omega
  steps i hi := by
    have h := tr.layers (2+i) (by simp [length]; omega)
    exact (tr.steps (2+i) (by simp [length]; omega)).projectL (by omega) (by omega)

def Trace.middle (tr : Trace hh S (.fork A B)) : Trace hh S B where
  run i := projB (tr.run (length A+5+i))
  layers i hi := by
    have h := tr.layers (length A+5+i) (by simp [length]; omega)
    have he := projB_layer (tr.run (length A+5+i)) (by omega) (by omega)
    omega
  steps i hi := by
    have h := tr.layers (length A+5+i) (by simp [length]; omega)
    exact (tr.steps (length A+5+i) (by simp [length]; omega)).projectB (by omega) (by omega)

def Trace.right (tr : Trace hh S (.fork A B)) : Trace hh S A where
  run i := projR (tr.run (length A+length B+8+i))
  layers i hi := by
    have h := tr.layers (length A+length B+8+i) (by simp [length]; omega)
    have he := projR_layer (tr.run (length A+length B+8+i)) (by omega) (by omega)
    omega
  steps i hi := by
    have h := tr.layers (length A+length B+8+i) (by simp [length]; omega)
    exact (tr.steps (length A+length B+8+i) (by simp [length]; omega)).projectR (by omega) (by omega)

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat}

abbrev Point := Vec 128 × ℤ

def point (f : Frame 128) (j : Nat) : Point := (pos f j,Geo.clock f j)
def Ordinary (x y : Point) : Prop := ∃ V : Vec 128, y.1 = x.1+V ∧ y.2 = x.2+Geo.sq V
def Entrance (H j : Nat) (x y : Point) : Prop :=
  ∃ (f : Frame 128) (v Y : Dir H), x = point f (j-1) ∧ y = point (child f j v Y) 0
def Exit (H j : Nat) (x y : Point) : Prop :=
  ∃ (f : Frame 128) (v Y : Dir H), x = point (child f j v Y) 16 ∧ y = point f (j+2)

theorem ordinary_point (f : Frame 128) (j : Nat) : Ordinary (point f j) (point f (j+1)) :=
  ⟨f.V,pos_next f j,clock_next f j⟩

theorem ordinary_leaf {hh : 0 < H} {S : Fibres 128 H t} {n : Nat}
    {x y : Key H (.leaf n)} (h : Step hh S (.leaf n) x y) : Ordinary x.2 y.2 := by
  cases h with
  | leaf x y f he =>
    change Ordinary (point f (BasePadded.stage x)) (point f (BasePadded.stage y))
    rw [he]
    exact ordinary_point _ _

def OrdinaryLayer (A B : Shape) (i : Nat) : Prop :=
  i = 0 ∨ i = length A+3 ∨ i = length A+length B+6 ∨
    i = 2*length A+length B+9 ∨ i = 2*length A+length B+10 ∨
    i = 2*length A+length B+11 ∨ i = 2*length A+length B+12

def Classification (H : Nat) (A B : Shape) (i : Nat) (x y : Point) : Prop :=
  (OrdinaryLayer A B i ∧ Ordinary x y) ∨
  (i = 1 ∧ Entrance H 2 x y) ∨ (i = length A+2 ∧ Exit H 2 x y) ∨
  (i = length A+4 ∧ Entrance H 6 x y) ∨ (i = length A+length B+5 ∧ Exit H 6 x y) ∨
  (i = length A+length B+7 ∧ Entrance H 10 x y) ∨
  (i = 2*length A+length B+8 ∧ Exit H 10 x y) ∨
  (2 ≤ i ∧ i < length A+2) ∨
  (length A+5 ≤ i ∧ i < length A+5+length B) ∨
  (length A+length B+8 ≤ i ∧ i < 2*length A+length B+8)

theorem Step.classify {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y) :
    Classification H A B (layer (.fork A B) x.1) x.2 y.2 := by
  cases h with
  | parent f h =>
    apply Or.inl
    constructor
    · cases h <;> simp [OrdinaryLayer,parentPoint,atPlace,layer,Parent.layer]
    · change Ordinary (point f _) (point f _)
      simp only [time]
      rw [h.time_step]
      exact ordinary_point _ _
  | enterL A B g k f =>
    exact Or.inr (Or.inl ⟨rfl, f,zeroDigit hh,S.pick (zeroDigit hh) k,rfl,
      by simp [liftL,startKey,atPlace,time_start,point,descendA]⟩)
  | exitL A B g k f =>
    exact Or.inr (Or.inr (Or.inl ⟨by simp [liftL,finishKey,atPlace,layer,layer_finish]; omega,
      f,zeroDigit hh,S.pick (zeroDigit hh) k,by simp [liftL,finishKey,atPlace,time_finish,point,descendA],rfl⟩))
  | enterB A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,f,g,S.pick g k,rfl,
      by simp [liftB,startKey,atPlace,time_start,point,descendB]⟩)))
  | exitB A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [liftB,finishKey,atPlace,layer,layer_finish]; omega,
      f,g,S.pick g k,by simp [liftB,finishKey,atPlace,time_finish,point,descendB],rfl⟩))))
  | enterR A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      f,zeroDigit hh,S.pick (zeroDigit hh) k,rfl,by simp [liftR,startKey,atPlace,time_start,point,descendA]⟩)))))
  | exitR A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [liftR,finishKey,atPlace,layer,layer_finish]; omega,
      f,zeroDigit hh,S.pick (zeroDigit hh) k,by simp [liftR,finishKey,atPlace,time_finish,point,descendA],rfl⟩))))))
  | insideL g h =>
    have he := h.layer_step
    rename_i x y
    have hy := layer_le A y.1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [liftL,layer],by simp [liftL,layer]; omega⟩)))))))
  | insideB h =>
    have he := h.layer_step
    rename_i x y
    have hy := layer_le B y.1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [liftB,layer],by simp [liftB,layer]; omega⟩))))))))
  | insideR g h =>
    have he := h.layer_step
    rename_i x y
    have hy := layer_le A y.1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simp [liftR,layer],by simp [liftR,layer]; omega⟩))))))))

variable {hh : 0 < H} {S : Fibres 128 H t} {s A B : Shape}

def Trace.Pt (tr : Trace hh S s) (i : Nat) : Point := (tr.run i).2

theorem Trace.classify (tr : Trace hh S (.fork A B)) (i : Nat) (hi : i < length (.fork A B)) :
    Classification H A B i (tr.Pt i) (tr.Pt (i+1)) := by
  have h := (tr.steps i hi).classify
  rwa [tr.layers i hi.le] at h

theorem Trace.ordinary (tr : Trace hh S (.fork A B)) (i : Nat) (hi : OrdinaryLayer A B i) :
    Ordinary (tr.Pt i) (tr.Pt (i+1)) := by
  have hlt : i < length (.fork A B) := by
    simp only [OrdinaryLayer] at hi
    simp only [length]
    omega
  have h := tr.classify i hlt
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact h.2
  all_goals unfold OrdinaryLayer at hi; omega

theorem Trace.entranceL (tr : Trace hh S (.fork A B)) : Entrance H 2 (tr.Pt 1) (tr.Pt 2) := by
  have h := tr.classify 1 (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · exact h.2
  all_goals omega

theorem Trace.exitL (tr : Trace hh S (.fork A B)) :
    Exit H 2 (tr.Pt (length A+2)) (tr.Pt (length A+3)) := by
  have h := tr.classify (length A+2) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.entranceB (tr : Trace hh S (.fork A B)) :
    Entrance H 6 (tr.Pt (length A+4)) (tr.Pt (length A+5)) := by
  have h := tr.classify (length A+4) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.exitB (tr : Trace hh S (.fork A B)) :
    Exit H 6 (tr.Pt (length A+length B+5)) (tr.Pt (length A+length B+6)) := by
  have h := tr.classify (length A+length B+5) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.entranceR (tr : Trace hh S (.fork A B)) :
    Entrance H 10 (tr.Pt (length A+length B+7)) (tr.Pt (length A+length B+8)) := by
  have h := tr.classify (length A+length B+7) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.exitR (tr : Trace hh S (.fork A B)) :
    Exit H 10 (tr.Pt (2*length A+length B+8)) (tr.Pt (2*length A+length B+9)) := by
  have h := tr.classify (2*length A+length B+8) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h.2
  all_goals omega

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
open scoped BigOperators
variable {H t : Nat}

def E (b : ℤ) (V : Vec 128) (x y : Point) : ℤ := energy b V x.1 y.1 (y.2-x.2)
def err (V : Vec 128) (x y : Point) : Vec 128 := y.1-x.1-V

theorem E_add (a b : ℤ) (V : Vec 128) (x y z : Point) :
    E a V x y + E b V y z = E (a+b) V x z := by
  unfold E
  rw [energy_add]
  congr 1
  ring

theorem Ordinary.energy (V : Vec 128) {x y : Point} (h : Ordinary x y) :
    E 1 V x y = Geo.sq (err V x y) := by
  obtain ⟨W,hP,hT⟩ := h
  unfold E err
  rw [hP,hT,add_sub_cancel_left,add_sub_cancel_left]
  exact ordinary_energy _ _ _

structure Bridge (H j : Nat) (x a b y : Point) where
  fL : Frame 128
  fR : Frame 128
  vL : Dir H
  vR : Dir H
  YL : Dir H
  YR : Dir H
  hL : x = point fL (j-1)
  hLC : a = point (child fL j vL YL) 0
  hRC : b = point (child fR j vR YR) 16
  hR : y = point fR (j+2)

def bridgeOf {j : Nat} {x a b y : Point} (hL : Entrance H j x a) (hR : Exit H j b y) :
    Bridge H j x a b y := by
  classical
  exact ⟨hL.choose,hR.choose,hL.choose_spec.choose,hR.choose_spec.choose,
    hL.choose_spec.choose_spec.choose,hR.choose_spec.choose_spec.choose,
    hL.choose_spec.choose_spec.choose_spec.1,hL.choose_spec.choose_spec.choose_spec.2,
    hR.choose_spec.choose_spec.choose_spec.1,hR.choose_spec.choose_spec.choose_spec.2⟩

namespace Bridge
variable {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)

def virtualL : Point := point br.fL j
def virtualR : Point := point br.fR (j+1)

def ends : Geo.Ends 128 H :=
  ⟨br.virtualL.1,br.virtualR.1,br.virtualL.2,br.virtualR.2,br.fL.V,br.fR.V,
    br.YL,br.YR,br.vR⟩

theorem child_points : a = (br.ends.childL,br.ends.timeL) ∧ b = (br.ends.childR,br.ends.timeR) := by
  constructor
  · apply br.hLC.trans
    simp [ends,virtualL,point,Ends.childL,Ends.timeL,child_pos_start,child_clock_start]
  · apply br.hRC.trans
    simp [ends,virtualR,point,Ends.childR,Ends.timeR,Ends.YR,child_pos_end,child_clock_end,add_assoc]

theorem ordinaryL (hj : 1 ≤ j) : Ordinary x br.virtualL := by
  have h := ordinary_point br.fL (j-1)
  rw [Nat.sub_add_cancel hj,← br.hL] at h
  exact h

theorem ordinaryR : Ordinary br.virtualR y := by
  have h := ordinary_point br.fR (j+1)
  rw [← br.hR] at h
  exact h

theorem left_err (hj : 1 ≤ j) (V : Vec 128) :
    err V x br.virtualL = br.fL.V-V := by
  calc
    _ = err V (point br.fL (j-1)) br.virtualL := congrArg (fun u => err V u br.virtualL) br.hL
    _ = _ := by
      simp only [virtualL,err,point]
      have h := pos_next br.fL (j-1)
      rw [Nat.sub_add_cancel hj] at h
      rw [h]
      abel

theorem right_err (V : Vec 128) :
    err V br.virtualR y = br.fR.V-V := by
  calc
    _ = err V br.virtualR (point br.fR (j+2)) := congrArg (fun u => err V br.virtualR u) br.hR
    _ = _ := by
      simp only [virtualR,err,point]
      have h := pos_next br.fR (j+1)
      rw [h]
      abel

theorem weighted (hh : 0 < H) (hj : 1 ≤ j) (V : Vec 128)
    (hchild : ∀ W : Vec 128, Geo.sq (b.1-a.1-scale 16 W) ≤ 32*E 16 W a b) :
    40*Geo.sq (err V br.virtualL br.virtualR)+
      90*(Geo.sq (err V x br.virtualL)+Geo.sq (err V br.virtualR y)) ≤
      100*(E 1 V x br.virtualL+E 1 V br.virtualL br.virtualR+E 1 V br.virtualR y) := by
  have h : Geo.sq (br.ends.childR-br.ends.childL-scale 16 (scale (R H) V)) ≤
      32*br.ends.childE (scale (R H) V) := by
    change Geo.sq ((br.ends.childR,br.ends.timeR).1-(br.ends.childL,br.ends.timeL).1-
      scale 16 (scale (R H) V)) ≤ 32*E 16 (scale (R H) V) (br.ends.childL,br.ends.timeL) (br.ends.childR,br.ends.timeR)
    rw [← br.child_points.1,← br.child_points.2]
    exact hchild _
  have he := br.ends.virtual_step hh (by decide) V h
  change 40*Geo.sq (err V br.virtualL br.virtualR)-
    4*(Geo.sq (br.fL.V-V)+Geo.sq (br.fR.V-V)) ≤ 100*E 1 V br.virtualL br.virtualR at he
  rw [br.left_err hj V,br.right_err V,(br.ordinaryL hj).energy,br.ordinaryR.energy,
    br.left_err hj V,br.right_err V]
  linarith [Geo.sq_nonneg (br.fL.V-V),Geo.sq_nonneg (br.fR.V-V)]

end Bridge

theorem sum_err (V : Vec 128) (pt : Nat → Point) (n : Nat) :
    (∑ i : Fin n, err V (pt i.val) (pt (i.val+1))) = (pt n).1-(pt 0).1-scale n V := by
  induction n with
  | zero =>
    funext i
    simp [scale]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    funext i
    simp [err,scale]
    ring

theorem sum_E (V : Vec 128) (pt : Nat → Point) (n : Nat) :
    (∑ i : Fin n, E 1 V (pt i.val) (pt (i.val+1))) = E n V (pt 0) (pt n) := by
  induction n with
  | zero => simp [E,energy]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,E_add]
    norm_cast

theorem ordinary_chain (V : Vec 128) (pt : Nat → Point) (n : Nat)
    (h : ∀ i < n, Ordinary (pt i) (pt (i+1))) :
    Geo.sq ((pt n).1-(pt 0).1-scale n V) ≤ (n:ℤ)*E n V (pt 0) (pt n) ∧
      (E n V (pt 0) (pt n) = 0 → ∀ i < n, err V (pt i) (pt (i+1)) = 0) := by
  let e : Fin n → Vec 128 := fun i => err V (pt i.val) (pt (i.val+1))
  have hsum : ∑ i, Geo.sq (e i) = E n V (pt 0) (pt n) := by
    rw [← sum_E V pt n]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((h i.val i.isLt).energy V).symm
  have hE := sq_sum_le e
  rw [hsum] at hE
  have he : ∑ i, e i = (pt n).1-(pt 0).1-scale n V := sum_err V pt n
  rw [he] at hE
  exact ⟨hE,fun hz i hi => sq_sum_zero e (hsum.trans hz) ⟨i,hi⟩⟩

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
open scoped BigOperators

def virtualIdx : Fin 3 → Fin 16 := ![2,6,10]
def ordinaryIdx : Fin 13 → Fin 16 := ![0,1,3,4,5,7,8,9,11,12,13,14,15]

theorem sum_split {M : Type} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i, f i = (∑ i, f (virtualIdx i))+(∑ i, f (ordinaryIdx i)) := by
  simp [virtualIdx,ordinaryIdx,Fin.sum_univ_succ]
  abel

def StepError (V : Vec 128) (pt : Nat → Point) (i : Fin 16) : Vec 128 :=
  err V (pt i.val) (pt (i.val+1))

def StepEnergy (V : Vec 128) (pt : Nat → Point) (i : Fin 16) : ℤ :=
  E 1 V (pt i.val) (pt (i.val+1))

def BridgeCharge (V : Vec 128) (pt : Nat → Point) (j : Nat) : Prop :=
  40*Geo.sq (err V (pt j) (pt (j+1)))+
    90*(Geo.sq (err V (pt (j-1)) (pt j))+Geo.sq (err V (pt (j+1)) (pt (j+2)))) ≤
    100*(E 1 V (pt (j-1)) (pt j)+E 1 V (pt j) (pt (j+1))+E 1 V (pt (j+1)) (pt (j+2)))

theorem coarse_chain (V : Vec 128) (pt : Nat → Point)
    (h0 : Ordinary (pt 0) (pt 1)) (h4 : Ordinary (pt 4) (pt 5))
    (h8 : Ordinary (pt 8) (pt 9)) (h12 : Ordinary (pt 12) (pt 13))
    (h13 : Ordinary (pt 13) (pt 14)) (h14 : Ordinary (pt 14) (pt 15))
    (h15 : Ordinary (pt 15) (pt 16))
    (hL : BridgeCharge V pt 2) (hB : BridgeCharge V pt 6) (hR : BridgeCharge V pt 10) :
    Geo.sq ((pt 16).1-(pt 0).1-scale 16 V) ≤ 32*E 16 V (pt 0) (pt 16) ∧
      (E 16 V (pt 0) (pt 16) = 0 → ∀ i < 16, err V (pt i) (pt (i+1)) = 0) := by
  let e := StepError V pt
  let en := StepEnergy V pt
  let A : Fin 3 → Vec 128 := fun i => e (virtualIdx i)
  let B : Fin 13 → Vec 128 := fun i => e (ordinaryIdx i)
  have hE : (∑ i, en i) = E 16 V (pt 0) (pt 16) := sum_E V pt 16
  have hsum : (∑ i, e i) = (pt 16).1-(pt 0).1-scale 16 V := sum_err V pt 16
  have hweight : 40*(∑ i, Geo.sq (A i))+90*(∑ i, Geo.sq (B i)) ≤
      100*(∑ i, en i) := by
    dsimp only [A,B,e,en,StepError,StepEnergy]
    simp only [virtualIdx,ordinaryIdx,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
      Fin.val_zero,Fin.val_succ,Fin.val_ofNat]
    norm_num
    have h0' := h0.energy V
    have h4' := h4.energy V
    have h8' := h8.energy V
    have h12' := h12.energy V
    have h13' := h13.energy V
    have h14' := h14.energy V
    have h15' := h15.energy V
    unfold BridgeCharge at hL hB hR
    norm_num at hL hB hR
    linarith only [hL,hB,hR,h0',h4',h8',h12',h13',h14',h15',
      Geo.sq_nonneg (err V (pt 0) (pt 1)), Geo.sq_nonneg (err V (pt 4) (pt 5)),
      Geo.sq_nonneg (err V (pt 8) (pt 9)), Geo.sq_nonneg (err V (pt 12) (pt 13)),
      Geo.sq_nonneg (err V (pt 13) (pt 14)), Geo.sq_nonneg (err V (pt 14) (pt 15)),
      Geo.sq_nonneg (err V (pt 15) (pt 16))]
  rw [hE] at hweight
  have h := coarse_bound A B _ hweight
  have hs : (∑ i, A i)+(∑ i, B i) = (pt 16).1-(pt 0).1-scale 16 V := (sum_split e).symm.trans hsum
  rw [hs] at h
  refine ⟨h.1,fun hz i hi => ?_⟩
  have hzA := (h.2 hz).1
  have hzB := (h.2 hz).2
  have hzero : (∑ i, Geo.sq (e i)) = 0 := by
    rw [sum_split]
    change (∑ i, Geo.sq (A i))+(∑ i, Geo.sq (B i)) = 0
    simp [hzA,hzB,Geo.sq]
  exact sq_sum_zero e hzero ⟨i,hi⟩

variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

def Trace.bridgeL (tr : Trace hh S (.fork A B)) :=
  bridgeOf tr.entranceL tr.exitL
def Trace.bridgeB (tr : Trace hh S (.fork A B)) :=
  bridgeOf tr.entranceB tr.exitB
def Trace.bridgeR (tr : Trace hh S (.fork A B)) :=
  bridgeOf tr.entranceR tr.exitR

def Trace.coarsePoints (tr : Trace hh S (.fork A B)) : Nat → Point
  | 0 => tr.Pt 0
  | 1 => tr.Pt 1
  | 2 => tr.bridgeL.virtualL
  | 3 => tr.bridgeL.virtualR
  | 4 => tr.Pt (length A+3)
  | 5 => tr.Pt (length A+4)
  | 6 => tr.bridgeB.virtualL
  | 7 => tr.bridgeB.virtualR
  | 8 => tr.Pt (length A+length B+6)
  | 9 => tr.Pt (length A+length B+7)
  | 10 => tr.bridgeR.virtualL
  | 11 => tr.bridgeR.virtualR
  | 12 => tr.Pt (2*length A+length B+9)
  | 13 => tr.Pt (2*length A+length B+10)
  | 14 => tr.Pt (2*length A+length B+11)
  | 15 => tr.Pt (2*length A+length B+12)
  | _ => tr.Pt (length (.fork A B))

def Trace.virtualPoints : {s : Shape} → Trace hh S s → Nat → Point
  | .leaf _,tr => tr.Pt
  | .fork _ _,tr => tr.coarsePoints

theorem lemma6 {s : Shape} (tr : Trace hh S s) (V : Vec 128) :
    Geo.sq ((tr.Pt (length s)).1-(tr.Pt 0).1-scale 16 V) ≤ 32*E 16 V (tr.Pt 0) (tr.Pt (length s)) ∧
      (E 16 V (tr.Pt 0) (tr.Pt (length s)) = 0 →
        ∀ i < 16, err V (tr.virtualPoints i) (tr.virtualPoints (i+1)) = 0) := by
  induction s generalizing V with
  | leaf n =>
    have h := ordinary_chain V tr.Pt 16 (fun i hi => ordinary_leaf (tr.steps i hi))
    have hn := Geo.sq_nonneg ((tr.Pt 16).1-(tr.Pt 0).1-scale 16 V)
    norm_num at h
    refine ⟨?_,h.2⟩
    change Geo.sq ((tr.Pt 16).1-(tr.Pt 0).1-scale 16 V) ≤ 32*E 16 V (tr.Pt 0) (tr.Pt 16)
    linarith [h.1]
  | fork A B ia ib =>
    have h0 := tr.ordinary 0 (by simp [OrdinaryLayer])
    have h4 := tr.ordinary (length A+3) (by simp [OrdinaryLayer])
    have h8 := tr.ordinary (length A+length B+6) (by simp [OrdinaryLayer])
    have h12 := tr.ordinary (2*length A+length B+9) (by simp [OrdinaryLayer])
    have h13 := tr.ordinary (2*length A+length B+10) (by simp [OrdinaryLayer])
    have h14 := tr.ordinary (2*length A+length B+11) (by simp [OrdinaryLayer])
    have h15 := tr.ordinary (2*length A+length B+12) (by simp [OrdinaryLayer])
    have hl := tr.bridgeL.weighted hh (by decide) V (fun W => by
      have h := (ia tr.left W).1
      simpa [Trace.Pt,Trace.left,projL,Nat.add_comm 2] using h)
    have hb := tr.bridgeB.weighted hh (by decide) V (fun W => by
      have h := (ib tr.middle W).1
      simpa [Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
    have hr := tr.bridgeR.weighted hh (by decide) V (fun W => by
      have h := (ia tr.right W).1
      have he : length A+length B+8+length A = 2*length A+length B+8 := by omega
      simpa [Trace.Pt,Trace.right,projR,he] using h)
    have hL : BridgeCharge V tr.coarsePoints 2 := hl
    have hB : BridgeCharge V tr.coarsePoints 6 := hb
    have hR : BridgeCharge V tr.coarsePoints 10 := hr
    have h15' : Ordinary (tr.coarsePoints 15) (tr.coarsePoints 16) := by
      change Ordinary (tr.Pt (2*length A+length B+12)) (tr.Pt (length (.fork A B)))
      have he : length (.fork A B) = 2*length A+length B+12+1 := by simp [length]; omega
      rwa [he]
    exact coarse_chain V tr.coarsePoints h0 h4 h8 h12 h13 h14 h15' hL hB hR

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {s : Shape}

theorem run_layers (run : Nat → Key H s) (n : Nat) (h0 : layer s (run 0).1 = 0)
    (hstep : ∀ i < n, Step hh S s (run i) (run (i+1))) :
    ∀ i ≤ n, layer s (run i).1 = i := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [(hstep i (by omega)).layer_step,ih (by omega)]

theorem ofRun (run : Nat → Key H s) (n : Nat)
    (h0 : layer s (run 0).1 = 0) (hn : layer s (run n).1 = length s)
    (hstep : ∀ i < n, Step hh S s (run i) (run (i+1))) :
    ∃ tr : Trace hh S s, tr.run = run := by
  have he := run_layers run n h0 hstep
  have hn' : length s = n := hn.symm.trans (he n le_rfl)
  refine ⟨⟨run,?_,?_⟩,rfl⟩
  · intro i hi
    exact he i (by omega)
  · intro i hi
    exact hstep i (by omega)

variable (hh S s) (W : Nat) (hW : Fits H s W)

def source : Fin W := embed hh S s W hW (physical hh S s (root 128) (start s))
def sink : Fin W := embed hh S s W hW (physical hh S s (root 128) (finish s))

def decodeVertex (i : Fin W) : Physical hh S s (root 128) :=
  if h : ∃ x, embed hh S s W hW x = i then h.choose else physical hh S s (root 128) (start s)

theorem decode_on (x : Physical hh S s (root 128)) :
    decodeVertex hh S s W hW (embed hh S s W hW x) = x := by
  unfold decodeVertex
  split
  · rename_i h
    exact (embed hh S s W hW).injective h.choose_spec
  · rename_i h
    exact False.elim (h ⟨x,rfl⟩)

theorem decode_step (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (i j : Fin W)
    (h : graph hh S s W hW a b i j = true) :
    Step hh S s (decodeVertex hh S s W hW i).val (decodeVertex hh S s W hW j).val := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := of_decide_eq_true h
  rw [decode_on,decode_on]
  exact arc_step hh S s (root 128) a b x y hx

def listRun (vs : List (Fin W)) (i : Nat) : Key H s :=
  (decodeVertex hh S s W hW ((source hh S s W hW :: vs)[i]?.getD (source hh S s W hW))).val

theorem walk_to_trace (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (vs : List (Fin W))
    (h : walk (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) vs) :
    ∃ tr : Trace hh S s, tr.run = listRun hh S s W hW vs ∧
      tr.run 0 = startKey s (root 128) ∧ tr.run (length s) = finishKey s (root 128) := by
  obtain ⟨hend,hchain⟩ := h
  let l := source hh S s W hW :: vs
  have hstart : listRun hh S s W hW vs 0 = startKey s (root 128) := by
    simp only [listRun,List.getElem?_cons_zero,Option.getD_some,source,decode_on]
    exact key_start hh S s _
  have hlast : listRun hh S s W hW vs vs.length = finishKey s (root 128) := by
    rw [List.getLast?_eq_getElem?] at hend
    simp only [List.length_cons,Nat.add_sub_cancel] at hend
    simp only [listRun,hend,Option.getD_some,sink,decode_on]
    exact key_finish hh S s _
  have hstep : ∀ i < vs.length, Step hh S s (listRun hh S s W hW vs i)
      (listRun hh S s W hW vs (i+1)) := by
    intro i hi
    have hi' : i+1 < l.length := by simp [l]; omega
    have he := List.isChain_iff_getElem.mp hchain i hi'
    apply decode_step hh S s W hW a b
    change graph hh S s W hW a b (l[i]?.getD (source hh S s W hW))
      (l[i+1]?.getD (source hh S s W hW)) = true
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hi']
    exact he
  have h0 : layer s (listRun hh S s W hW vs 0).1 = 0 := by
    rw [hstart]; exact layer_start _
  have hn : layer s (listRun hh S s W hW vs vs.length).1 = length s := by
    rw [hlast]; exact layer_finish _
  have hlen : vs.length = length s := (run_layers _ _ h0 hstep _ le_rfl).symm.trans hn
  obtain ⟨tr,htr⟩ := ofRun _ _ h0 hn hstep
  exact ⟨tr,htr,by rwa [htr],by rwa [htr,← hlen]⟩

end
end Reach285.RecGraph
end

section

namespace Reach285
noncomputable section
open OutputGap

variable {X Z Y M : Type}

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]

theorem push_isLaw (f : U → V) {μ : U → ℝ} (hμ : IsLaw μ) :
    IsLaw (push f μ) := by
  constructor
  · intro v
    exact Finset.sum_nonneg fun u _ => hμ.nonneg u
  · have he := Matching.push_expect f μ (fun _ => (1:ℝ))
    simpa only [mul_one,hμ.mass] using he

namespace Base
namespace Proc
open Matching

variable {d : Nat} {R A B CA CB : Type}
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype CA] [Fintype CB]

end Proc
end Base
end
end Reach285
end

section

namespace Reach285
noncomputable section

namespace JointInfo
variable {X Y : Type} [Fintype X] [Fintype Y]

def massEntropy (m : ℝ) : ℝ := -(m * Real.log m) / Real.log 2

theorem entropyBits_eq_sum (p : X → ℝ) : entropyBits p = ∑ x, massEntropy (p x) := by
  unfold entropyBits massEntropy
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem massEntropy_zero : massEntropy 0 = 0 := by simp [massEntropy]

theorem massEntropy_one : massEntropy 1 = 0 := by simp [massEntropy]

theorem massEntropy_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    massEntropy (a*b) = a * massEntropy b + b * massEntropy a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, massEntropy_zero]
  rcases hb.eq_or_lt with h' | h'
  · simp [← h', massEntropy_zero]
  unfold massEntropy
  rw [Real.log_mul h.ne' h'.ne']
  ring

theorem entropyBits_scale {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {a : ℝ} (ha : 0 ≤ a) :
    entropyBits (fun x => a * p x) =
      a * entropyBits p + (∑ x, p x) * massEntropy a := by
  simp only [entropyBits_eq_sum, massEntropy_mul ha (hp _), Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]

theorem entropyBits_slices (p : X × Y → ℝ) :
    entropyBits p = ∑ x, entropyBits (fun y => p (x,y)) := by
  simp only [entropyBits_eq_sum, Fintype.sum_prod_type]

def row (p : X × Y → ℝ) (x : X) : ℝ := ∑ y, p (x,y)
def col (p : X × Y → ℝ) (y : Y) : ℝ := ∑ x, p (x,y)

theorem row_mass (p : X × Y → ℝ) : ∑ x, row p x = ∑ a, p a := by
  simp only [row,Fintype.sum_prod_type]

theorem col_mass (p : X × Y → ℝ) : ∑ y, col p y = ∑ a, p a := by
  simp only [col,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Fintype X] in
theorem row_nonneg {p : X × Y → ℝ} (hp : ∀ a, 0 ≤ p a) (x : X) :
    0 ≤ row p x := Finset.sum_nonneg fun y _ => hp (x,y)

omit [Fintype Y] in
theorem col_nonneg {p : X × Y → ℝ} (hp : ∀ a, 0 ≤ p a) (y : Y) :
    0 ≤ col p y := Finset.sum_nonneg fun x _ => hp (x,y)

omit [Fintype X] in
theorem row_scale (p : X × Y → ℝ) (a : ℝ) :
    row (fun u => a * p u) = fun x => a * row p x := by
  funext x; simp only [row,Finset.mul_sum]

omit [Fintype Y] in
theorem col_scale (p : X × Y → ℝ) (a : ℝ) :
    col (fun u => a * p u) = fun y => a * col p y := by
  funext y; simp only [col,Finset.mul_sum]

def pairInfo (p : X × Y → ℝ) : ℝ :=
  entropyBits (row p) + entropyBits (col p) - entropyBits p - massEntropy (∑ a, p a)

theorem pairInfo_scale {p : X × Y → ℝ} (hp : ∀ x, 0 ≤ p x) {a : ℝ} (ha : 0 ≤ a) :
    pairInfo (fun x => a * p x) = a * pairInfo p := by
  unfold pairInfo
  rw [row_scale,col_scale,entropyBits_scale (row_nonneg hp) ha,
    entropyBits_scale (col_nonneg hp) ha,entropyBits_scale hp ha,
    row_mass,col_mass,← Finset.mul_sum,massEntropy_mul ha (Finset.sum_nonneg fun x _ => hp x)]
  ring

theorem pairInfo_zero : pairInfo (fun _ : X × Y => (0:ℝ)) = 0 := by
  simp [pairInfo,row,col,entropyBits_eq_sum,massEntropy_zero]

theorem entropyBits_kernel (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y = 1) :
    entropyBits (fun u : X × Y => μ u.1 * K u.1 u.2) =
      entropyBits μ + ∑ x, μ x * entropyBits (K x) := by
  rw [entropyBits_slices]
  simp only [entropyBits_scale (hK _) (hμ _),hK1,one_mul,Finset.sum_add_distrib,
    entropyBits_eq_sum]
  ring

theorem pairInfo_kernel (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : IsLaw μ) (hK : ∀ x, IsLaw (K x)) :
    pairInfo (fun u : X × Y => μ u.1 * K u.1 u.2) = infoBits μ K := by
  have hr : row (fun u : X × Y => μ u.1 * K u.1 u.2) = μ := by
    funext x; simp only [row,← Finset.mul_sum,(hK x).mass,mul_one]
  have hc : col (fun u : X × Y => μ u.1 * K u.1 u.2) = mixture μ K := rfl
  rw [pairInfo,hr,hc,entropyBits_kernel μ K hμ.nonneg (fun x => (hK x).nonneg)
    (fun x => (hK x).mass),← row_mass,hr,hμ.mass,massEntropy_one,
    infoBits_eq_entropy_sub μ K hμ.nonneg (fun x => (hK x).nonneg)]
  ring

def conditional (p : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  if row p x = 0 then col p y / (∑ u, p u) else p (x,y) / row p x

theorem conditional_law {p : X × Y → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hm : 0 < ∑ u, p u) (x : X) : IsLaw (conditional p x) := by
  constructor
  · intro y
    unfold conditional
    split
    · exact div_nonneg (col_nonneg hp y) hm.le
    · exact div_nonneg (hp _) (row_nonneg hp x)
  · unfold conditional
    by_cases h : row p x = 0
    · simp only [h,if_true,← Finset.sum_div,col_mass,div_self hm.ne']
    · simp only [h,if_false,← Finset.sum_div]
      exact div_self h

theorem conditional_factor {p : X × Y → ℝ} (hp : ∀ u, 0 ≤ p u) :
    (fun u : X × Y => row p u.1 * conditional p u.1 u.2) = p := by
  funext ⟨x,y⟩
  by_cases h : row p x = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp (x,y))).mp h y (Finset.mem_univ _)
    simp [h,hz]
  · rw [conditional,if_neg h,mul_div_cancel₀ _ h]

theorem normalized_row_law {p : X × Y → ℝ} (hp : ∀ u, 0 ≤ p u) (hm : 0 < ∑ u, p u) :
    IsLaw (fun x => row p x / (∑ u, p u)) := by
  constructor
  · exact fun x => div_nonneg (row_nonneg hp x) hm.le
  · rw [← Finset.sum_div,row_mass,div_self hm.ne']

theorem pairInfo_eq_infoBits {p : X × Y → ℝ} (hp : ∀ u, 0 ≤ p u) (hm : 0 < ∑ u, p u) :
    pairInfo p = (∑ u, p u) *
      infoBits (fun x => row p x / (∑ u, p u)) (conditional p) := by
  let m := ∑ u, p u
  let μ := fun x => row p x / m
  have he : (fun u : X × Y => m * (μ u.1 * conditional p u.1 u.2)) = p := by
    calc
      _ = (fun u : X × Y => row p u.1 * conditional p u.1 u.2) := by
        funext u
        dsimp [μ]
        rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']
      _ = p := conditional_factor hp
  calc
    _ = pairInfo (fun u : X × Y => m * (μ u.1 * conditional p u.1 u.2)) :=
      congrArg pairInfo he.symm
    _ = _ := by
      rw [pairInfo_scale (fun u => mul_nonneg ((normalized_row_law hp hm).nonneg u.1)
        ((conditional_law hp hm u.1).nonneg u.2)) hm.le,
        pairInfo_kernel μ _ (normalized_row_law hp hm) (conditional_law hp hm)]

theorem pairInfo_nonneg {p : X × Y → ℝ} (hp : ∀ u, 0 ≤ p u) : 0 ≤ pairInfo p := by
  rcases (Finset.sum_nonneg (fun u _ => hp u)).eq_or_lt with h | h
  · have he : p = fun _ => 0 := funext fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hp u)).mp h.symm u (Finset.mem_univ _)
    rw [he,pairInfo_zero]
  · rw [pairInfo_eq_infoBits hp h]
    exact mul_nonneg h.le (infoBits_nonneg _ _ (normalized_row_law hp h).nonneg
      (normalized_row_law hp h).mass (fun x => (conditional_law hp h x).nonneg)
      (fun x => (conditional_law hp h x).mass))

theorem pairInfo_le_width {p : X × Y → ℝ} (hp : ∀ u, 0 ≤ p u)
    {w : Nat} (hw : Fintype.card Y ≤ 2^w) : pairInfo p ≤ (∑ u, p u) * w := by
  rcases (Finset.sum_nonneg (fun u _ => hp u)).eq_or_lt with h | h
  · have he : p = fun _ => 0 := funext fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hp u)).mp h.symm u (Finset.mem_univ _)
    rw [← h,zero_mul,he,pairInfo_zero]
  · rw [pairInfo_eq_infoBits hp h]
    exact mul_le_mul_of_nonneg_left (infoBits_le_width _ _ (normalized_row_law hp h).nonneg
      (normalized_row_law hp h).mass (fun x => (conditional_law hp h x).nonneg)
      (fun x => (conditional_law hp h x).mass) hw) h.le

end JointInfo

end
end Reach285
end

section

namespace Reach285
noncomputable section
open JointInfo

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def jointCondInfo (p : U × V × W → ℝ) : ℝ :=
  ∑ v, pairInfo (fun u : U × W => p (u.1,v,u.2))

theorem jointCondInfo_nonneg {p : U × V × W → ℝ} (hp : ∀ u, 0 ≤ p u) :
    0 ≤ jointCondInfo p :=
  Finset.sum_nonneg fun v _ => pairInfo_nonneg (fun u => hp (u.1,v,u.2))

theorem jointCondInfo_le_width {p : U × V × W → ℝ} (hp : ∀ u, 0 ≤ p u)
    {w : Nat} (hw : Fintype.card W ≤ 2^w) : jointCondInfo p ≤ (∑ u, p u) * w := by
  unfold jointCondInfo
  calc
    _ ≤ ∑ v : V, (∑ u : U × W, p (u.1,v,u.2)) * (w : ℝ) :=
      Finset.sum_le_sum fun v _ => pairInfo_le_width (fun u => hp (u.1,v,u.2)) hw
    _ = _ := by
      simp only [← Finset.sum_mul,Fintype.sum_prod_type]
      rw [Finset.sum_comm]

theorem jointCondInfo_kernel (ν : V → ℝ) (μ : V → U → ℝ) (K : V → U → W → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v, IsLaw (μ v)) (hK : ∀ v u, IsLaw (K v u)) :
    jointCondInfo (fun t : U × V × W => ν t.2.1 * (μ t.2.1 t.1 * K t.2.1 t.1 t.2.2)) =
      condInfoBits ν μ K := by
  unfold jointCondInfo condInfoBits
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pairInfo_scale (fun u => mul_nonneg ((hμ v).nonneg u.1) ((hK v u.1).nonneg u.2))
      (hν v),pairInfo_kernel _ _ (hμ v) (hK v)]

namespace JointInfo

def uv (p : U × V × W → ℝ) (a : U × V) : ℝ := ∑ w, p (a.1,a.2,w)
def vw (p : U × V × W → ℝ) (a : V × W) : ℝ := ∑ u, p (u,a.1,a.2)
def vMarg (p : U × V × W → ℝ) (v : V) : ℝ := ∑ u, ∑ w, p (u,v,w)

theorem jointCondInfo_entropy (p : U × V × W → ℝ) :
    jointCondInfo p = entropyBits (uv p) + entropyBits (vw p) -
      entropyBits p - entropyBits (vMarg p) := by
  simp only [jointCondInfo,pairInfo,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    entropyBits_eq_sum,row,col,uv,vw,vMarg,Fintype.sum_prod_type]
  have h₁ : (∑ v : V, ∑ u : U, massEntropy (∑ w : W, p (u,v,w))) =
      ∑ u : U, ∑ v : V, massEntropy (∑ w : W, p (u,v,w)) := Finset.sum_comm
  have h₂ : (∑ v : V, ∑ u : U, ∑ w : W, massEntropy (p (u,v,w))) =
      ∑ u : U, ∑ v : V, ∑ w : W, massEntropy (p (u,v,w)) := Finset.sum_comm
  rw [h₁,h₂]

variable {D : Type} [Fintype D]

def dropLast (p : U × V × W × D → ℝ) (a : U × V × W) : ℝ :=
  ∑ d, p (a.1,a.2.1,a.2.2,d)

def dropThird (p : U × V × W × D → ℝ) (a : U × V × D) : ℝ :=
  ∑ w, p (a.1,a.2.1,w,a.2.2)

def condThird (p : U × V × W × D → ℝ) (a : U × (V × W) × D) : ℝ :=
  p (a.1,a.2.1.1,a.2.1.2,a.2.2)

def condLast (p : U × V × W × D → ℝ) (a : U × (V × D) × W) : ℝ :=
  p (a.1,a.2.1.1,a.2.2,a.2.1.2)

theorem jointCondInfo_chain_last (p : U × V × W × D → ℝ) :
    jointCondInfo p = jointCondInfo (dropLast p) + jointCondInfo (condThird p) := by
  simp only [jointCondInfo_entropy,uv,vw,vMarg,dropLast,condThird,
    entropyBits_eq_sum,Fintype.sum_prod_type]
  ring

theorem jointCondInfo_chain_third (p : U × V × W × D → ℝ) :
    jointCondInfo p = jointCondInfo (dropThird p) + jointCondInfo (condLast p) := by
  simp only [jointCondInfo_entropy,uv,vw,vMarg,dropThird,condLast,
    entropyBits_eq_sum,Fintype.sum_prod_type]
  have h₁ (u : U) (v : V) : (∑ w : W, ∑ d : D, p (u,v,w,d)) =
      ∑ d : D, ∑ w : W, p (u,v,w,d) := Finset.sum_comm
  have h₂ (v : V) :
      (∑ w : W, ∑ d : D, massEntropy (∑ u : U, p (u,v,w,d))) =
      ∑ d : D, ∑ w : W, massEntropy (∑ u : U, p (u,v,w,d)) := Finset.sum_comm
  have h₃ (u : U) (v : V) :
      (∑ w : W, ∑ d : D, massEntropy (p (u,v,w,d))) =
      ∑ d : D, ∑ w : W, massEntropy (p (u,v,w,d)) := Finset.sum_comm
  simp_rw [← h₁,← h₂,← h₃]
  ring

theorem condLast_slices (p : U × V × W × D → ℝ) :
    jointCondInfo (condLast p) = ∑ d, jointCondInfo (fun t : U × V × W => p (t.1,t.2.1,t.2.2,d)) := by
  simp only [jointCondInfo,condLast,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end JointInfo

end
end Reach285
end

section

namespace Reach285
noncomputable section
open JointInfo

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def flagLaw (P Q : U × V × W → ℝ) (u : U × V × W × Bool) : ℝ :=
  if u.2.2.2 then Q (u.1,u.2.1,u.2.2.1) else P (u.1,u.2.1,u.2.2.1) - Q (u.1,u.2.1,u.2.2.1)

omit [Fintype U] [Fintype V] [Fintype W] in
theorem flagLaw_nonneg {P Q : U × V × W → ℝ} (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u)
    (u : U × V × W × Bool) : 0 ≤ flagLaw P Q u := by
  unfold flagLaw
  split
  · exact hQ _
  · exact sub_nonneg.mpr (hQP _)

omit [Fintype U] [Fintype V] [Fintype W] in
theorem flagLaw_dropLast (P Q : U × V × W → ℝ) : dropLast (flagLaw P Q) = P := by
  funext ⟨u,v,w⟩
  simp [dropLast,flagLaw]

theorem flagLaw_mass (P Q : U × V × W → ℝ) :
    ∑ u, flagLaw P Q u = ∑ u, P u := by
  conv_rhs => rw [← flagLaw_dropLast P Q]
  simp only [dropLast,Fintype.sum_prod_type]

theorem flagLaw_condLast (P Q : U × V × W → ℝ) :
    jointCondInfo (condLast (flagLaw P Q)) = jointCondInfo (fun u => P u - Q u) + jointCondInfo Q := by
  rw [condLast_slices,Fintype.sum_bool]
  exact add_comm _ _

theorem accepted_info_le_flag {P Q : U × V × W → ℝ} (hQP : ∀ u, Q u ≤ P u) :
    jointCondInfo Q ≤ jointCondInfo (condLast (flagLaw P Q)) := by
  rw [flagLaw_condLast]
  exact le_add_of_nonneg_left (jointCondInfo_nonneg (fun u => sub_nonneg.mpr (hQP u)))

theorem flag_info_le {P Q : U × V × W → ℝ} (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u) :
    jointCondInfo (condLast (flagLaw P Q)) ≤ jointCondInfo P + ∑ u, P u := by
  have h₀ := jointCondInfo_chain_last (flagLaw P Q)
  rw [flagLaw_dropLast] at h₀
  have h₁ := jointCondInfo_chain_third (flagLaw P Q)
  have h₂ := jointCondInfo_nonneg (p := dropThird (flagLaw P Q))
    (fun u => Finset.sum_nonneg fun w _ => flagLaw_nonneg hQ hQP (u.1,u.2.1,w,u.2.2))
  have h₃ := jointCondInfo_le_width (p := condThird (flagLaw P Q))
    (fun u => flagLaw_nonneg hQ hQP (u.1,u.2.1.1,u.2.1.2,u.2.2))
    (w := 1) (by decide : Fintype.card Bool ≤ 2^1)
  have hm : ∑ u, condThird (flagLaw P Q) u = ∑ u, P u := by
    rw [← flagLaw_mass P Q]
    simp only [Fintype.sum_prod_type,condThird]
  rw [hm,Nat.cast_one,mul_one] at h₃
  linarith

theorem dominated_info_bound {P Q : U × V × W → ℝ} (hP : IsLaw P)
    (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u) :
    jointCondInfo Q ≤ jointCondInfo P + 1 := by
  have h := (accepted_info_le_flag hQP).trans (flag_info_le hQ hQP)
  rwa [hP.mass] at h

end
end Reach285
end

section

namespace Reach285
noncomputable section
open JointInfo

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

namespace JointInfo

theorem pairInfo_constant {p : U × W → ℝ} (w₀ : W)
    (h : ∀ u w, w ≠ w₀ → p (u,w) = 0) : pairInfo p = 0 := by
  classical
  have hp (u : U) (w : W) : p (u,w) = if w = w₀ then p (u,w₀) else 0 := by
    by_cases he : w = w₀
    · simp [he]
    · simp [he,h u w he]
  have hr : row p = fun u => p (u,w₀) := by
    funext u
    unfold row
    calc
      _ = ∑ w, if w = w₀ then p (u,w₀) else 0 := Finset.sum_congr rfl fun w _ => hp u w
      _ = _ := by simp
  have hc (w : W) : col p w = if w = w₀ then ∑ u, p (u,w₀) else 0 := by
    by_cases he : w = w₀
    · simp [he,col]
    · simp [he,col,fun u => h u w he]
  have hP : entropyBits p = entropyBits (row p) := by
    simp only [entropyBits_eq_sum,Fintype.sum_prod_type,hr]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc
      _ = ∑ w, if w = w₀ then massEntropy (p (u,w₀)) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hp u w]
        split <;> simp [massEntropy_zero]
      _ = _ := by simp
  have hC : entropyBits (col p) = massEntropy (∑ a, p a) := by
    rw [← row_mass,hr,entropyBits_eq_sum]
    simp_rw [hc]
    simp only [apply_ite,massEntropy_zero]
    simp
  rw [pairInfo,hP,hC]
  ring

omit [Fintype V] in

theorem jointCondInfo_constant {p : U × V × W → ℝ} [Fintype V] (pad : V → W)
    (h : ∀ u v w, w ≠ pad v → p (u,v,w) = 0) : jointCondInfo p = 0 := by
  unfold jointCondInfo
  exact Finset.sum_eq_zero fun v _ => pairInfo_constant (pad v) (fun u w => h u v w)

variable {D : Type} [Fintype D]

theorem dropLast_mass (p : U × V × W × D → ℝ) : ∑ u, dropLast p u = ∑ u, p u := by
  simp only [dropLast,Fintype.sum_prod_type]

theorem condThird_mass (p : U × V × W × D → ℝ) : ∑ u, condThird p u = ∑ u, p u := by
  simp only [condThird,Fintype.sum_prod_type]

theorem jointCondInfo_condThird_le {p : U × V × W × D → ℝ} (hp : ∀ u, 0 ≤ p u) :
    jointCondInfo (condThird p) ≤ jointCondInfo p := by
  rw [jointCondInfo_chain_last]
  exact le_add_of_nonneg_left (jointCondInfo_nonneg
    (fun u => Finset.sum_nonneg fun d _ => hp (u.1,u.2.1,u.2.2,d)))

end JointInfo

variable {T Z J : Type} [Fintype T] [Fintype Z] [Fintype J]

def simSlice (p : U × V × T × Bool × Z × J → ℝ) (d : Bool)
    (a : U × (V × T) × Z) : ℝ :=
  ∑ j, p (a.1,a.2.1.1,a.2.1.2,d,a.2.2,j)

theorem correction_information_bound {p : U × V × T × Bool × Z × J → ℝ}
    {trueLaw : U × (V × T) × Z → ℝ} (hp : IsLaw p) (ht : IsLaw trueLaw)
    (hdom : ∀ u, simSlice p true u ≤ trueLaw u)
    (pad : V × T → Z)
    (hpad : ∀ u v z, z ≠ pad v → simSlice p false (u,v,z) = 0)
    {w : Nat} (hw : Fintype.card J ≤ 2^w) :
    jointCondInfo p ≤ jointCondInfo (dropLast p) + jointCondInfo trueLaw + (w : ℝ) + 2 := by
  let q₁ : U × (V × T) × Bool × Z × J → ℝ := condThird p
  let q₂ : U × ((V × T) × Bool) × Z × J → ℝ := condThird q₁
  let q₃ : U × (((V × T) × Bool) × Z) × J → ℝ := condThird q₂
  have hq₁ : ∀ u, 0 ≤ q₁ u := fun u => hp.nonneg _
  have hq₂ : ∀ u, 0 ≤ q₂ u := fun u => hq₁ _
  have hq₃ : ∀ u, 0 ≤ q₃ u := fun u => hq₂ _
  have hm₁ : ∑ u, q₁ u = 1 := (condThird_mass p).trans hp.mass
  have hm₂ : ∑ u, q₂ u = 1 := (condThird_mass q₁).trans hm₁
  have hm₃ : ∑ u, q₃ u = 1 := (condThird_mass q₂).trans hm₂
  have hmD : ∑ u, dropLast q₁ u = 1 := (dropLast_mass q₁).trans hm₁
  have h₁ : jointCondInfo p = jointCondInfo (dropLast p) + jointCondInfo q₁ := jointCondInfo_chain_last p
  have h₂ : jointCondInfo q₁ = jointCondInfo (dropLast q₁) + jointCondInfo q₂ := jointCondInfo_chain_last q₁
  have h₃ : jointCondInfo q₂ = jointCondInfo (dropLast q₂) + jointCondInfo q₃ := jointCondInfo_chain_last q₂
  have hD := jointCondInfo_le_width (p := dropLast q₁)
    (fun u => Finset.sum_nonneg fun z _ => hq₁ (u.1,u.2.1,u.2.2,z))
    (w := 1) (by decide : Fintype.card Bool ≤ 2^1)
  rw [hmD,Nat.cast_one,one_mul] at hD
  have hJ := jointCondInfo_le_width hq₃ hw
  rw [hm₃,one_mul] at hJ
  let sim : U × (V × T) × Z × Bool → ℝ :=
    fun u => simSlice p u.2.2.2 (u.1,u.2.1,u.2.2.1)
  have hs : dropLast q₂ = condLast sim := by
    funext u
    rfl
  have hS : jointCondInfo (dropLast q₂) =
      jointCondInfo (simSlice p true) + jointCondInfo (simSlice p false) := by
    rw [hs,condLast_slices,Fintype.sum_bool]
  have hrej : jointCondInfo (simSlice p false) = 0 := jointCondInfo_constant pad hpad
  have hac : jointCondInfo (simSlice p true) ≤ jointCondInfo trueLaw + 1 :=
    dominated_info_bound (Q := simSlice p true) ht
      (fun u => Finset.sum_nonneg fun j _ => hp.nonneg _) hdom
  linarith only [h₁,h₂,h₃,hD,hJ,hS,hrej,hac]

theorem correction_information_budget {p : U × V × T × Bool × Z × J → ℝ}
    {truePrefix : U × V × T × Z → ℝ} (hp : IsLaw p) (ht : IsLaw truePrefix)
    (hdom : ∀ u, simSlice p true u ≤ condThird truePrefix u)
    (pad : V × T → Z)
    (hpad : ∀ u v z, z ≠ pad v → simSlice p false (u,v,z) = 0)
    {w : Nat} (hw : Fintype.card J ≤ 2^w) {Mc Mj : ℝ}
    (hMc : jointCondInfo (dropLast p) ≤ Mc) (hMj : jointCondInfo truePrefix ≤ Mj)
    (hmono : Mc ≤ Mj) :
    jointCondInfo p ≤ 2 * Mj + ((w : ℝ) + 1) + 1 := by
  have ht' : IsLaw (condThird truePrefix) := ⟨fun u => ht.nonneg _,
    (condThird_mass truePrefix).trans ht.mass⟩
  have h₁ := correction_information_bound hp ht' hdom pad hpad hw
  have h₂ := (jointCondInfo_condThird_le ht.nonneg).trans hMj
  linarith

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap

variable {X Z P C A B : Type}

def addRect (p : X → Z → P) (q : P → X → Z → C) (x : X) (z : Z) : P × C :=
  (p x z,q (p x z) x z)

theorem Rectangular.addRect {p : X → Z → P} (hp : Rectangular p)
    (q : P → X → Z → C) (hq : ∀ t, Rectangular (q t)) :
    Rectangular (addRect p q) := by
  intro x z x' z' h
  have h₁ : p x z = p x' z' := congrArg Prod.fst h
  have h₂ : q (p x z) x z = q (p x' z') x' z' := congrArg Prod.snd h
  rw [← h₁] at h₂
  unfold Reach285.addRect
  rw [hp h₁,(hq (p x z)) h₂]

theorem Rectangular.map_injective {p : X → Z → P} (hp : Rectangular p)
    {f : P → C} (hf : Function.Injective f) :
    Rectangular (fun x z => f (p x z)) := by
  intro x z x' z' h
  exact congrArg f (hp (hf h))

abbrev History (P C A B : Type) (i : Nat) := P × (Fin i → C × A × B)

structure Rounds (R X Z P C A B : Type) where
  pre : R → X → Z → P
  short : (i : Nat) → R → History P C A B i → X → Z → C
  sendA : (i : Nat) → R → History P C A B i → C → X → A
  sendB : (i : Nat) → R → History P C A B i → C → Z → B
  pre_rect : ∀ r, Rectangular (pre r)
  short_rect : ∀ i r t, Rectangular (short i r t)

variable {R : Type}

namespace Rounds
variable (π : Rounds R X Z P C A B)

def trace : (i : Nat) → R → X → Z → History P C A B i
  | 0, r, x, z => (π.pre r x z,fun j => Fin.elim0 j)
  | i+1, r, x, z =>
    let old := trace i r x z
    let c := π.short i r old x z
    (old.1,Fin.snoc old.2 (c,π.sendA i r old c x,π.sendB i r old c z))

def before (i : Nat) (r : R) : X → Z → History P C A B i × C :=
  addRect (π.trace i r) (π.short i r)

def last (i : Nat) (r : R) : X → Z → (History P C A B i × C) × A × B :=
  fun x z => let t := π.before i r x z
    (t,π.sendA i r t.1 t.2 x,π.sendB i r t.1 t.2 z)

def packLast (i : Nat) (t : (History P C A B i × C) × A × B) :
    History P C A B (i+1) :=
  (t.1.1.1, Fin.snoc t.1.1.2 (t.1.2,t.2.1,t.2.2))

theorem packLast_injective (i : Nat) :
    Function.Injective (packLast (P := P) (C := C) (A := A) (B := B) i) := by
  rintro ⟨⟨⟨p,t⟩,c⟩,a,b⟩ ⟨⟨⟨p',t'⟩,c'⟩,a',b'⟩ h
  have h₁ : p = p' := congrArg Prod.fst h
  have h₂ : Fin.snoc (α := fun _ => C × A × B) t (c,a,b) = Fin.snoc (α := fun _ => C × A × B) t' (c',a',b') := congrArg Prod.snd h
  have h₃ : t = t' := by
    funext j
    have hh := congrFun h₂ j.castSucc
    simpa using hh
  have h₄ : (c,a,b) = (c',a',b') := by
    have hh := congrFun h₂ (Fin.last i)
    simpa using hh
  exact Prod.ext (Prod.ext (Prod.ext h₁ h₃) (congrArg Prod.fst h₄))
    (Prod.ext (congrArg (fun t : C × A × B => t.2.1) h₄)
      (congrArg (fun t : C × A × B => t.2.2) h₄))

theorem prefix_succ (i : Nat) (r : R) (x : X) (z : Z) :
    π.trace (i+1) r x z = packLast i (π.last i r x z) := rfl

theorem last_rect {i : Nat} {r : R} (h : Rectangular (π.before i r)) :
    Rectangular (π.last i r) := by
  let Q := addLeft (π.before i r) (fun t x => π.sendA i r t.1 t.2 x)
  have hQ : Rectangular Q := h.addLeft _
  have h₂ := hQ.addRight (fun t z => π.sendB i r t.1.1 t.1.2 z)
  exact h₂.map_injective (Equiv.prodAssoc (History P C A B i × C) A B).injective

theorem prefix_rect (i : Nat) (r : R) : Rectangular (π.trace i r) := by
  induction i with
  | zero =>
    exact (π.pre_rect r).map_injective (f := fun p => (p,fun j : Fin 0 => Fin.elim0 j))
      (fun _ _ h => congrArg Prod.fst h)
  | succ i ih =>
    exact (π.last_rect (ih.addRect _ (π.short_rect i r))).map_injective (packLast_injective i)

theorem before_rect (i : Nat) (r : R) : Rectangular (π.before i r) :=
  (π.prefix_rect i r).addRect _ (π.short_rect i r)

end Rounds

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap JointInfo

structure InputFamily (Θ I J : Type) [Fintype Θ] [Fintype I] [Fintype J] where
  latent : Θ → ℝ
  left : Bool → Θ → I → ℝ
  right : Bool → Θ → J → ℝ
  latent_law : IsLaw latent
  left_law : ∀ z t, IsLaw (left z t)
  right_law : ∀ z t, IsLaw (right z t)

structure LocalKernels (R I J X Z : Type) [Fintype X] [Fintype Z] where
  f : R → I → X → ℝ
  g : R → J → Z → ℝ
  f_law : ∀ r i, IsLaw (f r i)
  g_law : ∀ r j, IsLaw (g r j)

variable {Θ I J R X Z T : Type}
  [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

theorem product_law {U V : Type} [Fintype U] [Fintype V]
    {p : U → ℝ} {q : V → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    IsLaw (fun u : U × V => p u.1 * q u.2) := by
  constructor
  · exact fun u => mul_nonneg (hp.nonneg u.1) (hq.nonneg u.2)
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,hq.mass,mul_one,hp.mass]

namespace InputFamily
variable (D : InputFamily Θ I J)

def raw (z : Bool) (θ : Θ) (u : I × J) : ℝ := D.left z θ u.1 * D.right z θ u.2

theorem raw_law (z : Bool) (θ : Θ) : IsLaw (D.raw z θ) :=
  product_law (D.left_law z θ) (D.right_law z θ)

def context (ν : R → ℝ) (t : Θ × R) : ℝ := D.latent t.1 * ν t.2

theorem context_law {ν : R → ℝ} (hν : IsLaw ν) : IsLaw (D.context ν) :=
  product_law D.latent_law hν

end InputFamily

namespace LocalKernels
variable (κ : LocalKernels R I J X Z)

def run (p : R → X → Z → T) (r : R) (u : I × J) : T → ℝ :=
  rectLaw (κ.f r u.1) (κ.g r u.2) (p r)

omit [Fintype I] [Fintype J] [Fintype R] in
theorem run_law (p : R → X → Z → T) (r : R) (u : I × J) : IsLaw (κ.run p r u) :=
  (κ.f_law ..).rect (κ.g_law ..) _

end LocalKernels

namespace InputFamily
variable (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)

def jointInput (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    (I × J) × (Θ × R) × T → ℝ :=
  fun u => D.context ν u.2.1 * (D.raw z u.2.1.1 u.1 * κ.run p u.2.1.2 u.1 u.2.2)

theorem jointInput_law {ν : R → ℝ} (hν : IsLaw ν) (p : R → X → Z → T) (z : Bool) :
    IsLaw (D.jointInput κ ν p z) := by
  constructor
  · intro u
    exact mul_nonneg ((D.context_law hν).nonneg u.2.1)
      (mul_nonneg ((D.raw_law z u.2.1.1).nonneg u.1) ((κ.run_law p u.2.1.2 u.1).nonneg u.2.2))
  · unfold jointInput
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Θ × R) (α₂ := T)]
    simp only [← Finset.mul_sum,(κ.run_law p _ _).mass,mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(D.raw_law z _).mass,mul_one,(D.context_law hν).mass]

def budget (ν : R → ℝ) (p : R → X → Z → T) : ℝ :=
  condInfoBits (D.context ν) (fun t => D.raw false t.1) (fun t => κ.run p t.2)

theorem budget_eq_joint {ν : R → ℝ} (hν : IsLaw ν) (p : R → X → Z → T) :
    D.budget κ ν p = jointCondInfo (D.jointInput κ ν p false) := by
  exact (jointCondInfo_kernel _ _ _ (D.context_law hν).nonneg
    (fun t => D.raw_law false t.1) (fun t u => κ.run_law p t.2 u)).symm

def obs (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    (Θ × R) × T → ℝ :=
  tagged (D.context ν) (fun t => mixture (D.raw z t.1) (κ.run p t.2))

theorem obs_tv (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) :
    tv (D.obs κ ν p false) (D.obs κ ν p true) =
      ∑ t : Θ × R, D.context ν t *
        tv (mixture (D.raw false t.1) (κ.run p t.2))
           (mixture (D.raw true t.1) (κ.run p t.2)) :=
  tagged_tv (D.context_law hν) _ _

end InputFamily

def Hu (D : InputFamily Θ I J) (u r : Nat) (M : Nat → ℝ) (eps : ℝ) : Prop :=
  ∀ (R X Z P C A B : Type) [Fintype R] [Fintype X] [Fintype Z] [Fintype P]
    [Fintype C] [Fintype A] [Fintype B],
    ∀ (ν : R → ℝ) (κ : LocalKernels R I J X Z) (π : Rounds R X Z P C A B),
      IsLaw ν → Fintype.card C ≤ 2^u →
      (∀ i ≤ r, D.budget κ ν (π.trace i) ≤ M i) →
      tv (D.obs κ ν (π.trace r) false) (D.obs κ ν (π.trace r) true) ≤ eps

end
end Reach285
end

section

namespace Reach285
noncomputable section

namespace ChildProduct
open Independent

variable {ι A Y : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype Y]

abbrev Others (ι : Type) (i : ι) (A : Type) := {j : ι // j ≠ i} → A

def merge (i : ι) (a : A) (w : Others ι i A) : ι → A :=
  (Equiv.funSplitAt i A).symm (a,w)

omit [Fintype ι] [Fintype A] in
theorem merge_self (i : ι) (a : A) (w : Others ι i A) : merge i a w i = a := by
  exact congrArg Prod.fst ((Equiv.funSplitAt i A).apply_symm_apply (a,w))

omit [Fintype ι] [Fintype A] in
theorem merge_other (i : ι) (a : A) (w : Others ι i A) (j : {j // j ≠ i}) :
    merge i a w j.1 = w j := by
  exact congrFun (congrArg Prod.snd ((Equiv.funSplitAt i A).apply_symm_apply (a,w))) j

omit [Fintype ι] [Fintype A] in
theorem merge_split (i : ι) (x : ι → A) : merge i (x i) (fun j => x j.1) = x :=
  (Equiv.funSplitAt i A).symm_apply_apply x

def restMass (μ : ι → A → ℝ) (i : ι) (w : Others ι i A) : ℝ :=
  ∏ j : {j : ι // j ≠ i}, μ j.1 (w j)

theorem restMass_law {μ : ι → A → ℝ} (hμ : ∀ j, IsLaw (μ j)) (i : ι) :
    IsLaw (restMass μ i) := by
  constructor
  · exact fun w => Finset.prod_nonneg fun j _ => (hμ j.1).nonneg (w j)
  · unfold restMass
    rw [← Fintype.prod_sum]
    simp only [(hμ _).mass, Finset.prod_const_one]

omit [Fintype A] in
theorem prodMass_split (μ : ι → A → ℝ) (i : ι) (x : ι → A) :
    prodMass μ x = μ i (x i) * restMass μ i (fun j => x j.1) := by
  unfold prodMass restMass
  rw [← Finset.prod_erase_mul Finset.univ (fun j => μ j (x j)) (Finset.mem_univ i)]
  rw [mul_comm]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase i) (by simp) _

omit [Fintype A] in
theorem prodMass_merge (μ : ι → A → ℝ) (i : ι) (a : A) (w : Others ι i A) :
    prodMass μ (merge i a w) = μ i a * restMass μ i w := by
  rw [prodMass_split μ i,merge_self]
  simp only [restMass,merge_other]

theorem split_expect (μ : ι → A → ℝ) (i : ι) (f : (ι → A) → ℝ) :
    ∑ x, prodMass μ x * f x =
      ∑ a, μ i a * (∑ w, restMass μ i w * f (merge i a w)) := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt i A).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  change prodMass μ (merge i a w) * f (merge i a w) = _
  rw [prodMass_merge,mul_assoc]

def insertedChannel (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) (a : A) (y : Y) : ℝ :=
  ∑ w, restMass μ i w * K (merge i a w) y

theorem insertedChannel_law {μ : ι → A → ℝ} (hμ : ∀ j, IsLaw (μ j))
    {K : (ι → A) → Y → ℝ} (hK : ∀ x, IsLaw (K x)) (i : ι) (a : A) :
    IsLaw (insertedChannel μ K i a) := by
  exact ⟨fun y => Finset.sum_nonneg fun w _ =>
    mul_nonneg ((restMass_law hμ i).nonneg w) ((hK _).nonneg y),
    mixture_sum _ _ (restMass_law hμ i).mass (fun w => (hK _).mass)⟩

variable [DecidableEq A]

omit [Fintype Y] in
theorem inserted_marg (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) (a : A) (y : Y) :
    marg (fun x => prodMass μ x * K x y) i a = μ i a * insertedChannel μ K i a y := by
  classical
  unfold marg
  rw [Finset.sum_filter]
  simp only [← mul_ite_zero]
  rw [split_expect μ i]
  simp only [merge_self, mul_ite_zero, Finset.sum_ite_irrel]
  
  simp [insertedChannel]

omit [Fintype Y] [DecidableEq A] in
theorem inserted_mix (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) :
    mixture (μ i) (insertedChannel μ K i) = mixture (prodMass μ) K := by
  funext y
  exact (split_expect μ i (fun x => K x y)).symm

theorem inserted_info (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) :
    infoBits (μ i) (insertedChannel μ K i) = infoBits (μ i) (coordLaw μ K i) := by
  unfold infoBits
  rw [inserted_mix,coordLaw_output]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : μ i a = 0
  · simp [h]
  · have hk : insertedChannel μ K i a = coordLaw μ K i a := by
      funext y
      apply mul_left_cancel₀ h
      exact (inserted_marg μ K i a y).symm.trans (coordLaw_mul (A := fun _ : ι => A) μ K i a y).symm
    rw [hk]

variable {V : Type} [Fintype V]

def productJoint (ν : V → ℝ) (μ : V → ι → A → ℝ) (K : V → (ι → A) → Y → ℝ) :
    (ι → A) × V × Y → ℝ :=
  fun t => ν t.2.1 * (prodMass (μ t.2.1) t.1 * K t.2.1 t.1 t.2.2)

end ChildProduct

end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct OutputGap

namespace ChildSampling

variable {ι Θ I J R X Z T : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
  [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

def uniform (ι : Type) [Fintype ι] (_ : ι) : ℝ := 1 / (Fintype.card ι : ℝ)

omit [DecidableEq ι] in
theorem uniform_law (h : 0 < Fintype.card ι) : IsLaw (uniform ι) := by
  constructor
  · intro i; unfold uniform; positivity
  · unfold uniform
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

theorem prodLaw {A : Type} [Fintype A] {μ : ι → A → ℝ} (h : ∀ i, IsLaw (μ i)) :
    IsLaw (prodMass μ) :=
  ⟨prodMass_nonneg _ (fun i => (h i).nonneg),prodMass_sum _ (fun i => (h i).mass)⟩

abbrev Seed (ι Θ R : Type) := Σ i : ι, Others ι i Θ × R

def seedLaw (D : InputFamily Θ I J) (ν : R → ℝ) (s : Seed ι Θ R) : ℝ :=
  uniform ι s.1 * (prodMass (fun _ => D.latent) s.2.1 * ν s.2.2)

theorem seedLaw_law (D : InputFamily Θ I J) {ν : R → ℝ} (hν : IsLaw ν)
    (hι : 0 < Fintype.card ι) : IsLaw (seedLaw (ι := ι) D ν) := by
  constructor
  · intro s
    exact mul_nonneg ((uniform_law hι).nonneg s.1)
      (mul_nonneg ((restMass_law (fun _ : ι => D.latent_law) s.1).nonneg s.2.1) (hν.nonneg s.2.2))
  · unfold seedLaw
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    change (∑ i : ι, ∑ w : Others ι i Θ, ∑ r : R,
      uniform ι i * (prodMass (fun _ => D.latent) w * ν r)) = 1
    have hs (i : ι) : (∑ w : Others ι i Θ, prodMass (fun _ => D.latent) w) = 1 :=
      (restMass_law (fun _ : ι => D.latent_law) i).mass
    simp only [← Finset.mul_sum,hν.mass,mul_one,hs,(uniform_law hι).mass]

def contextEquiv (ι Θ R : Type) [DecidableEq ι] :
    Θ × Seed ι Θ R ≃ (ι × (ι → Θ)) × R where
  toFun t := ((t.2.1,merge t.2.1 t.1 t.2.2.1),t.2.2.2)
  invFun t := (t.1.2 t.1.1,⟨t.1.1, (fun j => t.1.2 j.1,t.2)⟩)
  left_inv t := by
    rcases t with ⟨a,⟨i,w,r⟩⟩
    have hm : (fun j : {j : ι // j ≠ i} => merge i a w j.1) = w := funext (merge_other i a w)
    change (merge i a w i,(⟨i,((fun j => merge i a w j.1),r)⟩ : Seed ι Θ R)) = (a,(⟨i,(w,r)⟩ : Seed ι Θ R))
    rw [merge_self,hm]
  right_inv t := by
    rcases t with ⟨⟨i,x⟩,r⟩
    change ((i,merge i (x i) (fun j => x j.1)),r) = ((i,x),r)
    rw [merge_split]

def arrayEquiv (k A B : Type) : (k → A × B) ≃ (k → A) × (k → B) where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] [Fintype I] [Fintype J] in
theorem prodMass_pairs (l : ι → I → ℝ) (r : ι → J → ℝ) (x : ι → I × J) :
    prodMass (fun i a => l i a.1 * r i a.2) x =
      prodMass l (fun i => (x i).1) * prodMass r (fun i => (x i).2) := by
  simp only [prodMass,Finset.prod_mul_distrib]

omit [Fintype ι] [Fintype I] [Fintype J] in
theorem merge_pairs (i : ι) (a : I × J) (w : Others ι i (I × J)) :
    arrayEquiv ι I J (merge i a w) =
     (merge i a.1 (fun j => (w j).1), merge i a.2 (fun j => (w j).2)) := by
  refine Prod.ext ?_ ?_
  · funext k
    change (merge i a w k).1 = merge i a.1 (fun j => (w j).1) k
    by_cases h : k = i
    · subst k; simp only [merge_self]
    · exact (congrArg Prod.fst (merge_other i a w ⟨k,h⟩)).trans
        (merge_other i a.1 (fun j => (w j).1) ⟨k,h⟩).symm
  · funext k
    change (merge i a w k).2 = merge i a.2 (fun j => (w j).2) k
    by_cases h : k = i
    · subst k; simp only [merge_self]
    · exact (congrArg Prod.snd (merge_other i a w ⟨k,h⟩)).trans
        (merge_other i a.2 (fun j => (w j).2) ⟨k,h⟩).symm

omit [Fintype T] in

theorem rectLaw_mix_product {U V : Type} [Fintype U] [Fintype V]
    (l : U → ℝ) (r : V → ℝ) (f : U → X → ℝ) (g : V → Z → ℝ)
    {p : X → Z → T} (hp : Rectangular p) :
    rectLaw (mixture l f) (mixture r g) p =
      fun t => ∑ u, l u * (∑ v, r v * rectLaw (f u) (g v) p t) := by
  rw [rectLaw_mix_left (μ := l) f _ hp]
  funext t
  unfold mixture
  refine Finset.sum_congr rfl fun u _ => congrArg (l u * ·) ?_
  calc
    _ = rectLaw (mixture r g) (f u) (fun z x => p x z) t :=
      congrFun (rectLaw_swap (f u) (mixture r g) p) t
    _ = ∑ v, r v * rectLaw (g v) (f u) (fun z x => p x z) t :=
      congrFun (rectLaw_mix_left (μ := r) g (f u) hp.swap) t
    _ = _ := Finset.sum_congr rfl fun v _ =>
      congrArg (r v * ·) (congrFun (rectLaw_swap (f u) (g v) p).symm t)

omit [Fintype R] in

def embedKernels (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) : LocalKernels (Seed ι Θ R) I J X Z where
  f s a := mixture (prodMass (fun j => D.left false (s.2.1 j)))
    (fun w => κ.f s.2.2 (merge s.1 a w))
  g s b := mixture (prodMass (fun j => D.right false (s.2.1 j)))
    (fun w => κ.g s.2.2 (merge s.1 b w))
  f_law s _a := (prodLaw (fun j => D.left_law false (s.2.1 j))).mix (fun _ => κ.f_law ..)
  g_law s _b := (prodLaw (fun j => D.right_law false (s.2.1 j))).mix (fun _ => κ.g_law ..)

omit [Fintype R] [Fintype T] in
theorem run_inserted (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (s : Seed ι Θ R) (a : I × J) (μ : ι → I × J → ℝ)
    (hrest : ∀ (j : {j : ι // j ≠ s.1}) (x : I × J),
      μ j.1 x = D.left false (s.2.1 j) x.1 * D.right false (s.2.1 j) x.2) :
    (embedKernels D κ).run (fun s => p s.2.2) s a =
      insertedChannel μ (fun x => κ.run p s.2.2 (arrayEquiv ι I J x)) s.1 a := by
  funext y
  change rectLaw (mixture (prodMass (fun j => D.left false (s.2.1 j)))
      (fun w => κ.f s.2.2 (merge s.1 a.1 w)))
    (mixture (prodMass (fun j => D.right false (s.2.1 j)))
      (fun w => κ.g s.2.2 (merge s.1 a.2 w))) (p s.2.2) y = _
  rw [rectLaw_mix_product _ _ _ _ (hp s.2.2)]
  unfold insertedChannel
  rw [← Equiv.sum_comp (arrayEquiv {j : ι // j ≠ s.1} I J).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  change prodMass (fun j => D.left false (s.2.1 j)) w *
    (prodMass (fun j => D.right false (s.2.1 j)) v *
      rectLaw (κ.f s.2.2 (merge s.1 a.1 w)) (κ.g s.2.2 (merge s.1 a.2 v)) (p s.2.2) y) =
    restMass μ s.1 (fun j => (w j,v j)) *
      κ.run p s.2.2 (arrayEquiv ι I J (merge s.1 a (fun j => (w j,v j)))) y
  rw [merge_pairs]
  simp only [LocalKernels.run,restMass,hrest,Finset.prod_mul_distrib,prodMass]
  ring

end ChildSampling

namespace Rounds
variable {R S X Z P C A B : Type}

def seedMap (π : Rounds R X Z P C A B) (f : S → R) : Rounds S X Z P C A B where
  pre s := π.pre (f s)
  short i s := π.short i (f s)
  sendA i s := π.sendA i (f s)
  sendB i s := π.sendB i (f s)
  pre_rect s := π.pre_rect (f s)
  short_rect i s := π.short_rect i (f s)

theorem seedMap_trace (π : Rounds R X Z P C A B) (f : S → R) (i : Nat) (s : S) :
    (π.seedMap f).trace i s = π.trace i (f s) := by
  funext x z
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [trace]
    rw [ih]
    rfl

end Rounds

end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap JointInfo

variable {X Z T C : Type} [Fintype X] [Fintype Z] [Fintype C]

theorem rectLaw_fst (μ : X → ℝ) (ν : Z → ℝ) (p : X → Z → T × C) (t : T) :
    (∑ c, rectLaw μ ν p (t,c)) = rectLaw μ ν (fun x z => (p x z).1) t := by
  classical
  unfold rectLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases he : p x z with ⟨t',c'⟩
  by_cases h : t' = t
  · simp [he,h]
  · simp [he,h]

variable {Θ I J R : Type} [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype T]

namespace InputFamily
variable (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)

omit [Fintype R] [Fintype T] in
theorem jointInput_dropLast (ν : R → ℝ) (p : R → X → Z → T × C) (z : Bool) :
    dropLast (D.jointInput κ ν p z) = D.jointInput κ ν (fun r x y => (p r x y).1) z := by
  funext u
  simp only [dropLast,jointInput,← Finset.mul_sum,LocalKernels.run,rectLaw_fst]

theorem budget_pair_le (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T × C)
    {u : Nat} (hu : Fintype.card C ≤ 2^u) :
    D.budget κ ν p ≤ D.budget κ ν (fun r x z => (p r x z).1) + u := by
  rw [D.budget_eq_joint κ hν,D.budget_eq_joint κ hν,jointCondInfo_chain_last,
    D.jointInput_dropLast]
  let q := D.jointInput κ ν p false
  have hq := D.jointInput_law κ hν p false
  have h := jointCondInfo_le_width (p := condThird q) (fun x => hq.nonneg _) hu
  rw [condThird_mass,hq.mass,one_mul] at h
  exact add_le_add le_rfl h

end InputFamily

namespace Rounds
variable {P A B : Type}

def unpackLast (i : Nat) (t : History P C A B (i+1)) :
    (History P C A B i × C) × A × B :=
  (((t.1,fun j => t.2 j.castSucc),(t.2 (Fin.last i)).1),
      (t.2 (Fin.last i)).2)

def lastEquiv (i : Nat) :
    ((History P C A B i × C) × A × B) ≃ History P C A B (i+1) where
  toFun := packLast i
  invFun := unpackLast i
  left_inv t := by
    rcases t with ⟨⟨⟨p,h⟩,c⟩,a,b⟩
    simp [unpackLast,packLast]
  right_inv t := by
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [packLast,unpackLast]
    · simp [packLast,unpackLast]

variable (π : Rounds R X Z P C A B) [Fintype P] [Fintype A] [Fintype B]

theorem before_budget (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (i : Nat) {u : Nat} (hu : Fintype.card C ≤ 2^u) :
    D.budget κ ν (π.before i) ≤ D.budget κ ν (π.trace i) + u :=
  D.budget_pair_le κ ν hν (π.before i) hu

end Rounds

variable {Y : Type} [Fintype Y]

omit [Fintype T] [Fintype Y] in
theorem rectLaw_equiv (e : T ≃ Y) (μ : X → ℝ) (ν : Z → ℝ) (p : X → Z → T) :
    rectLaw μ ν (fun x z => e (p x z)) = fun y => rectLaw μ ν p (e.symm y) := by
  funext y
  simp only [rectLaw]
  congr 1
  funext x
  congr 1
  funext z
  rw [← e.eq_symm_apply]

theorem infoBits_equiv_output (e : T ≃ Y) (μ : I → ℝ) (K : I → T → ℝ) :
    infoBits μ (fun u y => K u (e.symm y)) = infoBits μ K := by
  unfold infoBits
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold klBits
  simp only [mixture]
  rw [Equiv.sum_comp e.symm (fun y => K i y * Real.log (K i y / ∑ x, μ x * K x y))]

theorem tv_equiv_output (e : T ≃ Y) (p q : T → ℝ) :
    tv (fun y => p (e.symm y)) (fun y => q (e.symm y)) = tv p q := by
  unfold tv
  exact congrArg (fun a : ℝ => a / 2) (Equiv.sum_comp e.symm (fun t => |p t - q t|))

namespace InputFamily
variable (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)

theorem budget_equiv (e : T ≃ Y) (ν : R → ℝ) (p : R → X → Z → T) :
    D.budget κ ν (fun r x z => e (p r x z)) = D.budget κ ν p := by
  unfold budget condInfoBits LocalKernels.run
  simp_rw [rectLaw_equiv,infoBits_equiv_output]

omit [Fintype R] [Fintype T] [Fintype Y] in
theorem obs_equiv (e : T ≃ Y) (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    D.obs κ ν (fun r x z => e (p r x z)) z =
      fun y => D.obs κ ν p z (y.1,e.symm y.2) := by
  unfold obs tagged mixture LocalKernels.run
  simp_rw [rectLaw_equiv]

theorem obs_tv_equiv (e : T ≃ Y) (ν : R → ℝ) (p : R → X → Z → T) :
    tv (D.obs κ ν (fun r x z => e (p r x z)) false)
       (D.obs κ ν (fun r x z => e (p r x z)) true) =
      tv (D.obs κ ν p false) (D.obs κ ν p true) := by
  rw [D.obs_equiv κ,D.obs_equiv κ]
  exact tv_equiv_output (Equiv.prodCongr (Equiv.refl (Θ × R)) e) _ _

end InputFamily

def Hlast (D : InputFamily Θ I J) (L S eps : ℝ) : Prop :=
  ∀ (R X Z P A B : Type) [Fintype R] [Fintype X] [Fintype Z] [Fintype P]
    [Fintype A] [Fintype B],
    ∀ (ν : R → ℝ) (κ : LocalKernels R I J X Z) (p : R → X → Z → P)
      (a : R → P → X → A) (b : R → P → Z → B),
    IsLaw ν → (∀ r, Rectangular (p r)) →
    let π := fun r x z => (p r x z,a r (p r x z) x,b r (p r x z) z)
    D.budget κ ν p ≤ L → D.budget κ ν π ≤ S →
      tv (D.obs κ ν π false) (D.obs κ ν π true) ≤ eps

theorem Hu_of_Hlast {D : InputFamily Θ I J} {u i : Nat} {M : Nat → ℝ} {eps : ℝ}
    (h : Hlast D (M i + u) (M (i+1)) eps) : Hu D u (i+1) M eps := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  have he : (fun r x z => Rounds.lastEquiv i (π.last i r x z)) = π.trace (i+1) := by
    funext r x z
    exact (π.prefix_succ i r x z).symm
  have hL := (π.before_budget D κ ν hν i hu).trans
    (add_le_add (hM i (by omega)) le_rfl)
  have hS : D.budget κ ν (π.last i) ≤ M (i+1) := by
    rw [← D.budget_equiv κ (Rounds.lastEquiv i) ν (π.last i),he]
    exact hM _ (by omega)
  have hh := h R X Z (History P C A B i × C) A B ν κ (π.before i)
    (fun r t x => π.sendA i r t.1 t.2 x) (fun r t z => π.sendB i r t.1 t.2 z)
    hν (π.before_rect i) hL hS
  rw [← he,D.obs_tv_equiv κ]
  exact hh

end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap

namespace OrFamily
variable {ι Θ I J R X Z T : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
  [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

def active (i j : ι) (z : Bool) : Bool := if j = i then z else false

omit [Fintype ι] in
theorem active_self (i : ι) (z : Bool) : active i i z = z := by simp [active]
omit [Fintype ι] in
theorem active_other {i j : ι} (h : j ≠ i) (z : Bool) : active i j z = false := by simp [active,h]
omit [Fintype ι] in
theorem active_zero (i j : ι) : active i j false = false := by simp [active]

def family (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι) :
    InputFamily (ι × (ι → Θ)) (ι → I) (ι → J) where
  latent t := uniform ι t.1 * prodMass (fun _ => D.latent) t.2
  left z t := prodMass (fun j => D.left (active t.1 j z) (t.2 j))
  right z t := prodMass (fun j => D.right (active t.1 j z) (t.2 j))
  latent_law := product_law (uniform_law hι) (prodLaw (fun _ => D.latent_law))
  left_law _z _t := prodLaw (fun _j => D.left_law _ _)
  right_law _z _t := prodLaw (fun _j => D.right_law _ _)

def childLaws (D : InputFamily Θ I J) (z : Bool) (i : ι) (θ : ι → Θ) (j : ι) : I × J → ℝ :=
  D.raw (active i j z) (θ j)

def zeroLaws (D : InputFamily Θ I J) (θ : ι → Θ) (j : ι) : I × J → ℝ := D.raw false (θ j)

omit [Fintype ι] in
theorem childLaws_zero (D : InputFamily Θ I J) (i : ι) (θ : ι → Θ) :
    childLaws D false i θ = zeroLaws D θ := by
  funext j a
  rw [childLaws,active_zero]
  rfl

theorem raw_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (z : Bool) (i : ι) (θ : ι → Θ) (x : ι → I × J) :
    (family D hι).raw z (i,θ) (arrayEquiv ι I J x) = prodMass (childLaws D z i θ) x := by
  exact (prodMass_pairs (fun j => D.left (active i j z) (θ j))
    (fun j => D.right (active i j z) (θ j)) x).symm

def channel (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T) (r : R)
    (x : ι → I × J) : T → ℝ := κ.run p r (arrayEquiv ι I J x)

omit [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J] [Fintype R] in
theorem channel_law (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T) (r : R)
    (x : ι → I × J) : IsLaw (channel κ p r x) := κ.run_law _ _ _

def plainContext (D : InputFamily Θ I J) (ν : R → ℝ) (t : (ι → Θ) × R) : ℝ :=
  prodMass (fun _ => D.latent) t.1 * ν t.2

theorem plainContext_law (D : InputFamily Θ I J) {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (plainContext (ι := ι) D ν) := product_law (prodLaw (fun _ => D.latent_law)) hν

omit [Fintype R] in
theorem context_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (ν : R → ℝ) (t : Θ × Seed ι Θ R) :
    D.context (seedLaw D ν) t = (family D hι).context ν (contextEquiv ι Θ R t) := by
  rcases t with ⟨θ,⟨i,w,r⟩⟩
  change D.latent θ * (uniform ι i * (prodMass (fun _ => D.latent) w * ν r)) =
    (uniform ι i * prodMass (fun _ => D.latent) (merge i θ w)) * ν r
  rw [prodMass_merge]
  unfold restMass prodMass
  ring

omit [Fintype R] [Fintype T] in

theorem run_relabel (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (t : Θ × Seed ι Θ R) (z : Bool) (a : I × J) :
    (embedKernels D κ).run (fun s => p s.2.2) t.2 a =
      insertedChannel (childLaws D z t.2.1 (merge t.2.1 t.1 t.2.2.1))
        (channel κ p t.2.2.2) t.2.1 a := by
  apply run_inserted D κ p hp t.2 a
  intro j x
  unfold childLaws
  rw [active_other j.2,merge_other]
  rfl

omit [Fintype R] [Fintype ι] in
theorem raw_selected (D : InputFamily Θ I J) (t : Θ × Seed ι Θ R) (z : Bool) :
    D.raw z t.1 = childLaws D z t.2.1 (merge t.2.1 t.1 t.2.2.1) t.2.1 := by
  unfold childLaws
  rw [active_self,merge_self]

theorem info_relabel {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)
    (μ : V → ℝ) (K : V → T → ℝ) :
    infoBits μ K = infoBits (fun u => μ (e u)) (fun u => K (e u)) := by
  have hm : mixture (fun u => μ (e u)) (fun u => K (e u)) = mixture μ K := by
    funext y
    exact Equiv.sum_comp e (fun v => μ v * K v y)
  unfold infoBits
  rw [hm]
  exact (Equiv.sum_comp e (fun v => μ v * klBits (K v) (mixture μ K))).symm

omit [Fintype R] in
theorem parent_info (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (z : Bool) (i : ι) (θ : ι → Θ) (r : R) :
    infoBits ((family D hι).raw z (i,θ)) (κ.run p r) =
      infoBits (prodMass (childLaws D z i θ)) (channel κ p r) := by
  rw [info_relabel (arrayEquiv ι I J)]
  simp_rw [raw_relabel]
  rfl

omit [Fintype R] [Fintype T] in
theorem parent_mix (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (z : Bool) (i : ι) (θ : ι → Θ) (r : R) :
    mixture ((family D hι).raw z (i,θ)) (κ.run p r) =
      mixture (prodMass (childLaws D z i θ)) (channel κ p r) := by
  funext y
  unfold mixture
  rw [← Equiv.sum_comp (arrayEquiv ι I J)]
  simp_rw [raw_relabel]
  rfl

omit [Fintype R] [Fintype T] in

theorem obs_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) (z : Bool) :
    D.obs (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) z =
      fun t => (family D hι).obs κ ν p z (contextEquiv ι Θ R t.1,t.2) := by
  funext t
  unfold InputFamily.obs tagged
  rw [context_relabel D hι ν]
  apply congrArg ((family D hι).context ν (contextEquiv ι Θ R t.1) * ·)
  change mixture (D.raw z t.1.1) ((embedKernels D κ).run (fun s => p s.2.2) t.1.2) t.2 =
    mixture ((family D hι).raw z (contextEquiv ι Θ R t.1).1) (κ.run p (contextEquiv ι Θ R t.1).2) t.2
  rw [raw_selected D t.1 z]
  have hk : (embedKernels D κ).run (fun s => p s.2.2) t.1.2 =
      insertedChannel (childLaws D z t.1.2.1 (merge t.1.2.1 t.1.1 t.1.2.2.1))
        (channel κ p t.1.2.2.2) t.1.2.1 := funext (run_relabel D κ p hp t.1 z)
  rw [hk,inserted_mix]
  exact congrFun (parent_mix D hι κ p z t.1.2.1 _ t.1.2.2.2).symm t.2

theorem tv_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    tv (D.obs (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) false)
       (D.obs (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) true) =
    tv ((family D hι).obs κ ν p false) ((family D hι).obs κ ν p true) := by
  rw [obs_relabel D hι κ ν p hp,obs_relabel D hι κ ν p hp]
  exact tv_equiv_output
    (Equiv.prodCongr (contextEquiv ι Θ R).symm (Equiv.refl T)) _ _

theorem parent_budget (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) :
    (family D hι).budget κ ν p =
      condInfoBits (plainContext D ν) (fun t => prodMass (zeroLaws D t.1))
        (fun t => channel κ p t.2) := by
  unfold InputFamily.budget condInfoBits
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := ι) (α₂ := ι → Θ)]
  simp only [parent_info,childLaws_zero]
  have he (i : ι) (θ : ι → Θ) (r : R) :
      (family D hι).context ν ((i,θ),r) =
        uniform ι i * plainContext D ν (θ,r) := by
    change (uniform ι i * prodMass (fun _ => D.latent) θ) * ν r = _
    unfold plainContext
    ring
  simp only [he,mul_assoc,← Finset.mul_sum]
  rw [← Finset.sum_mul,(uniform_law hι).mass,one_mul]
  rw [Fintype.sum_prod_type]

omit [Fintype R] in
theorem child_info_relabel (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (t : Θ × Seed ι Θ R) :
    infoBits (D.raw false t.1) ((embedKernels D κ).run (fun s => p s.2.2) t.2) =
      infoBits (zeroLaws D (merge t.2.1 t.1 t.2.2.1) t.2.1)
        (insertedChannel (zeroLaws D (merge t.2.1 t.1 t.2.2.1))
          (channel κ p t.2.2.2) t.2.1) := by
  rw [raw_selected D t false,childLaws_zero]
  have hk : (embedKernels D κ).run (fun s => p s.2.2) t.2 =
      insertedChannel (childLaws D false t.2.1 (merge t.2.1 t.1 t.2.2.1))
        (channel κ p t.2.2.2) t.2.1 := funext (run_relabel D κ p hp t false)
  rw [hk,childLaws_zero]

theorem child_budget_average (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    D.budget (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) =
      (∑ i : ι, condInfoBits (plainContext D ν) (fun t => zeroLaws D t.1 i)
        (fun t => insertedChannel (zeroLaws D t.1) (channel κ p t.2) i)) / Fintype.card ι := by
  let f := fun t : (ι × (ι → Θ)) × R => (family D hι).context ν t *
      infoBits (zeroLaws D t.1.2 t.1.1)
        (insertedChannel (zeroLaws D t.1.2) (channel κ p t.2) t.1.1)
  unfold InputFamily.budget condInfoBits
  calc
    _ = ∑ t : Θ × Seed ι Θ R, f (contextEquiv ι Θ R t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [context_relabel D hι ν,child_info_relabel D κ p hp]
      rfl
    _ = ∑ t, f t := Equiv.sum_comp _ _
    _ = _ := by
      simp only [f,Fintype.sum_prod_type (α₁ := ι × (ι → Θ)) (α₂ := R),
        Fintype.sum_prod_type (α₁ := ι) (α₂ := ι → Θ)]
      have he (i : ι) (θ : ι → Θ) (r : R) :
          (family D hι).context ν ((i,θ),r) =
            (1 / (Fintype.card ι : ℝ)) * plainContext D ν (θ,r) := by
        change (uniform ι i * prodMass (fun _ => D.latent) θ) * ν r = _
        unfold uniform plainContext
        ring
      simp only [he,mul_assoc,← Finset.mul_sum]
      simp only [Fintype.sum_prod_type (α₁ := ι → Θ) (α₂ := R),one_div]
      ring

theorem child_budget_le (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ) (hν : IsLaw ν)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    D.budget (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) ≤
      (family D hι).budget κ ν p / Fintype.card ι := by
  classical
  rw [child_budget_average D hι κ ν p hp,parent_budget]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [condInfoBits,inserted_info]
  exact sum_condInfoBits_le (A := fun _ : ι => I × J) (plainContext D ν)
    (fun t => zeroLaws D t.1) (fun t => channel κ p t.2)
    (plainContext_law D hν).nonneg (fun t j => (D.raw_law false (t.1 j)).nonneg)
    (fun t x => (channel_law κ p t.2 x).nonneg)

theorem lemma4 (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (u r : Nat) (M : Nat → ℝ) (eps : ℝ)
    (h : Hu D u r (fun i => M i / Fintype.card ι) eps) :
    Hu (family D hι) u r M eps := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  let κ' := embedKernels D κ
  let π' := π.seedMap (fun s : Seed ι Θ R => s.2.2)
  have he (i : Nat) : π'.trace i = fun s => π.trace i s.2.2 :=
    funext (π.seedMap_trace (fun s : Seed ι Θ R => s.2.2) i)
  have hν' : IsLaw (seedLaw (ι := ι) D ν) := seedLaw_law D hν hι
  have hb (i : Nat) (hi : i ≤ r) :
      D.budget κ' (seedLaw D ν) (π'.trace i) ≤ M i / Fintype.card ι := by
    rw [he]
    exact (child_budget_le D hι κ ν hν (π.trace i) (π.prefix_rect i)).trans
      (div_le_div_of_nonneg_right (hM i hi) (by positivity))
  have hh := h (Seed ι Θ R) X Z P C A B (seedLaw D ν) κ' π' hν' hu hb
  rw [he,tv_relabel D hι κ ν (π.trace r) (π.prefix_rect r)] at hh
  exact hh

end OrFamily

end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace SelectBudget
variable {V Y C T : Type} [Fintype V] [Fintype Y] [Fintype C] [Fintype T]

theorem blocks_chain (ν : V → ℝ) (a : V → Y → ℝ) (b : V → C → ℝ)
    (K : V → Y × C → T → ℝ) (_hν : ∀ v, 0 ≤ ν v)
    (ha : ∀ v, IsLaw (a v)) (hb : ∀ v, IsLaw (b v))
    (hK : ∀ v x, IsLaw (K v x)) :
    condInfoBits ν (fun v (x : Y × C) => a v x.1 * b v x.2) K =
      condInfoBits ν a (fun v y => mixture (b v) (fun c => K v (y,c))) +
      condInfoBits (fun t : V × Y => ν t.1 * a t.1 t.2) (fun t => b t.1)
        (fun t c => K t.1 (t.2,c)) := by
  unfold condInfoBits
  have he (v : V) := infoBits_chain (a v) (fun _ : Y => b v) (fun y c => K v (y,c))
    (ha v).nonneg (fun _ => (hb v).nonneg) (fun y c => (hK v (y,c)).nonneg)
  simp_rw [he, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [condInfoBits,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem marginal_budget (ν : V → ℝ) (a : V → Y → ℝ) (b : V → C → ℝ)
    (K : V → Y × C → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (ha : ∀ v, IsLaw (a v)) (hb : ∀ v, IsLaw (b v))
    (hK : ∀ v x, IsLaw (K v x)) :
    condInfoBits ν a (fun v y => mixture (b v) (fun c => K v (y,c))) ≤
      condInfoBits ν (fun v (x : Y × C) => a v x.1 * b v x.2) K := by
  rw [blocks_chain ν a b K hν ha hb hK]
  apply le_add_of_nonneg_right
  unfold condInfoBits
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (hν t.1) ((ha t.1).nonneg t.2))
      ((hb t.1).info_nonneg (fun c => hK t.1 (t.2,c)))

theorem revealed_budget (ν : V → ℝ) (a : V → Y → ℝ) (b : V → C → ℝ)
    (K : V → Y × C → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (ha : ∀ v, IsLaw (a v)) (hb : ∀ v, IsLaw (b v))
    (hK : ∀ v x, IsLaw (K v x)) :
    condInfoBits (fun t : V × Y => ν t.1 * a t.1 t.2) (fun t => b t.1)
      (fun t c => K t.1 (t.2,c)) ≤
      condInfoBits ν (fun v (x : Y × C) => a v x.1 * b v x.2) K := by
  rw [blocks_chain ν a b K hν ha hb hK]
  apply le_add_of_nonneg_left
  unfold condInfoBits
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (hν v) ((ha v).info_nonneg (fun y => (hb v).mix (fun c => hK v (y,c))))

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

theorem except_budget (ν : V → ℝ) (μ : V → ι → D → ℝ)
    (K : V → (ι → D) → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    (bad : V → ι) {M : ℝ}
    (hM : condInfoBits ν (fun v => prodMass (μ v)) K ≤ M) :
    (∑ i, ∑ v, ν v * (if i = bad v then 0 else
      infoBits (μ v i) (insertedChannel (μ v) (K v) i))) / Fintype.card ι ≤
      M / Fintype.card ι := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ hM
  unfold condInfoBits
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hν v)
  calc
    _ ≤ ∑ i, infoBits (μ v i) (insertedChannel (μ v) (K v) i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact (hμ v i).info_nonneg (insertedChannel_law (hμ v) (hK v) i)
      · rfl
    _ ≤ _ := by
      simp only [inserted_info]
      exact sum_infoBits_le (A := fun _ : ι => D) _ _
        (fun i => (hμ v i).nonneg) (fun x => (hK v x).nonneg)

variable {G H W J : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype W] [Fintype J]

theorem chosen_group_budget (ν : V → ℝ) (μ : V → G × H → D → ℝ)
    (K : V → (G × H → D) → T → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    (g : V → G) :
    (∑ x : H, condInfoBits ν (fun v => μ v (g v,x))
      (fun v => insertedChannel (μ v) (K v) (g v,x))) ≤
      jointCondInfo (productJoint ν μ K) := by
  unfold productJoint
  rw [jointCondInfo_kernel ν (fun v => prodMass (μ v)) K hν
    (fun v => prodLaw (hμ v)) hK]
  unfold condInfoBits
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hν v)
  let f : H ↪ G × H := ⟨fun x => (g v,x),fun _ _ h => congrArg Prod.snd h⟩
  calc
    _ = ∑ i ∈ Finset.univ.map f, infoBits (μ v i) (insertedChannel (μ v) (K v) i) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ i, infoBits (μ v i) (insertedChannel (μ v) (K v) i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun i _ _ => (hμ v i).info_nonneg (insertedChannel_law (hμ v) (hK v) i)
    _ ≤ _ := by
      simp only [inserted_info]
      exact sum_infoBits_le (A := fun _ : G × H => D) _ _
        (fun i => (hμ v i).nonneg) (fun x => (hK v x).nonneg)

end SelectBudget
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace SelectFamily
variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

abbrev Latent (G H S L : Type) := (G × H) × ((G → S) × (G × H → L))

def selector (g j : G) : Bool := decide (j = g)

def family (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) :
    InputFamily (Latent G H S L) ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) where
  latent t := (uniform G t.1.1 * uniform H t.1.2) *
    (prodMass (fun _ => A.latent) t.2.1 * prodMass (fun _ => B.latent) t.2.2)
  left z t x := prodMass (fun j => A.left (selector t.1.1 j) (t.2.1 j)) x.1 *
    prodMass (fun k => B.left (OrFamily.active t.1 k z) (t.2.2 k)) x.2
  right z t x := prodMass (fun j => A.right (selector t.1.1 j) (t.2.1 j)) x.1 *
    prodMass (fun k => B.right (OrFamily.active t.1 k z) (t.2.2 k)) x.2
  latent_law := product_law (product_law (uniform_law hg) (uniform_law hh))
    (product_law (prodLaw (fun _ => A.latent_law)) (prodLaw (fun _ => B.latent_law)))
  left_law _z _t := product_law (prodLaw (fun _ => A.left_law _ _))
    (prodLaw (fun _ => B.left_law _ _))
  right_law _z _t := product_law (prodLaw (fun _ => A.right_law _ _))
    (prodLaw (fun _ => B.right_law _ _))

def aLaws (A : InputFamily S I J) (g : G) (θ : G → S) (j : G) : I × J → ℝ :=
  A.raw (selector g j) (θ j)

def bLaws (B : InputFamily L U V) (θ : G × H → L) (z : Bool) (k : G × H) (j : G × H) :
    U × V → ℝ := B.raw (OrFamily.active k j z) (θ j)

def bZero (B : InputFamily L U V) (θ : G × H → L) (j : G × H) :=
  B.raw false (θ j)

omit [Fintype G] [Fintype H] in
theorem bLaws_zero (B : InputFamily L U V) (θ : G × H → L) (k : G × H) :
    bLaws B θ false k = bZero B θ := by
  funext j a
  unfold bLaws bZero
  rw [OrFamily.active_zero]

def rawEquiv (G H I J U V : Type) :
    ((G × H → U × V) × (G → I × J)) ≃
    ((G → I) × (G × H → U)) × ((G → J) × (G × H → V)) where
  toFun q := ((fun j => (q.2 j).1,fun k => (q.1 k).1),
    (fun j => (q.2 j).2,fun k => (q.1 k).2))
  invFun q := (fun k => (q.1.2 k,q.2.2 k),fun j => (q.1.1 j,q.2.1 j))
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_relabel (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) (t : Latent G H S L)
    (z : Bool) (q : (G × H → U × V) × (G → I × J)) :
    (family A B hg hh).raw z t (rawEquiv G H I J U V q) =
      prodMass (bLaws B t.2.2 z t.1) q.1 * prodMass (aLaws A t.1.1 t.2.1) q.2 := by
  change (prodMass (fun j => A.left (selector t.1.1 j) (t.2.1 j)) (fun j => (q.2 j).1) *
    prodMass (fun k => B.left (OrFamily.active t.1 k z) (t.2.2 k)) (fun k => (q.1 k).1)) *
    (prodMass (fun j => A.right (selector t.1.1 j) (t.2.1 j)) (fun j => (q.2 j).2) *
    prodMass (fun k => B.right (OrFamily.active t.1 k z) (t.2.2 k)) (fun k => (q.1 k).2)) =
    prodMass (fun k a => B.left (OrFamily.active t.1 k z) (t.2.2 k) a.1 *
      B.right (OrFamily.active t.1 k z) (t.2.2 k) a.2) q.1 *
    prodMass (fun j a => A.left (selector t.1.1 j) (t.2.1 j) a.1 *
      A.right (selector t.1.1 j) (t.2.1 j) a.2) q.2
  rw [prodMass_pairs,prodMass_pairs]
  ring

def channel (κ : LocalKernels R ((G → I) × (G × H → U))
      ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (t : Latent G H S L × R)
    (q : (G × H → U × V) × (G → I × J)) : T → ℝ :=
  κ.run p t.2 (rawEquiv G H I J U V q)

omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype S] [Fintype L] in
theorem channel_law (κ : LocalKernels R ((G → I) × (G × H → U))
      ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (t : Latent G H S L × R)
    (q : (G × H → U × V) × (G → I × J)) : IsLaw (channel κ p t q) :=
  κ.run_law _ _ _

theorem parent_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (p : R → X → Z → T) :
    (family A B hg hh).budget κ ν p =
      condInfoBits ((family A B hg hh).context ν)
        (fun t q => prodMass (bZero B t.1.2.2) q.1 * prodMass (aLaws A t.1.1.1 t.1.2.1) q.2)
        (channel κ p) := by
  unfold InputFamily.budget condInfoBits
  refine Finset.sum_congr rfl fun t _ => congrArg ((family A B hg hh).context ν t * ·) ?_
  change infoBits ((family A B hg hh).raw false t.1) (κ.run p t.2) = _
  rw [OrFamily.info_relabel (rawEquiv G H I J U V)]
  simp_rw [raw_relabel,bLaws_zero]
  rfl

theorem selector_budget [DecidableEq I] [DecidableEq J]
    (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν p ≤ M) :
    (∑ i : G, ∑ t : (Latent G H S L × R) × (G × H → U × V),
      ((family A B hg hh).context ν t.1 * prodMass (bZero B t.1.1.2.2) t.2) *
        (if i = t.1.1.1.1 then 0 else
          infoBits (aLaws A t.1.1.1.1 t.1.1.2.1 i)
            (insertedChannel (aLaws A t.1.1.1.1 t.1.1.2.1)
              (fun y => channel κ p t.1 (t.2,y)) i))) /
      Fintype.card G ≤ M / Fintype.card G := by
  let ν₀ := (family A B hg hh).context ν
  let b := fun t : Latent G H S L × R => prodMass (bZero B t.1.2.2)
  let a := fun t : Latent G H S L × R => aLaws A t.1.1.1 t.1.2.1
  let K := channel (S := S) (L := L) κ p
  have hv := ((family A B hg hh).context_law hν).nonneg
  have hb (t : Latent G H S L × R) : IsLaw (b t) := prodLaw (fun k => B.raw_law false (t.1.2.2 k))
  have ha (t : Latent G H S L × R) (j : G) : IsLaw (a t j) :=
    A.raw_law (selector t.1.1.1 j) (t.1.2.1 j)
  have hk (t : Latent G H S L × R) (q : (G × H → U × V) × (G → I × J)) : IsLaw (K t q) :=
    channel_law κ p t q
  rw [parent_budget] at hM
  apply SelectBudget.except_budget (fun t : (Latent G H S L × R) × (G × H → U × V) => ν₀ t.1 * b t.1 t.2)
    (fun t => a t.1) (fun t y => K t.1 (t.2,y))
    (fun t => mul_nonneg (hv t.1) ((hb t.1).nonneg t.2))
    (fun t j => ha t.1 j) (fun t y => hk t.1 (t.2,y)) (fun t => t.1.1.1.1)
  exact (SelectBudget.revealed_budget ν₀ b (fun t => prodMass (a t)) K hv hb
    (fun t => prodLaw (ha t)) hk).trans hM

end SelectFamily
end
end Reach285
end

section

namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap JointInfo Proc

abbrev RawLeft (d : Nat) := Config (d+1) × MatrixIn (d+1)
abbrev RawRight (d : Nat) := Config (d+1)
abbrev RawContext (d : Nat) := Site (d+1) × Config (d+1)

def familyLeft (d : Nat) (z : Bool) (t : RawContext d) : RawLeft d → ℝ :=
  push (fun w : MatrixIn (d+1) × Config (d+1) =>
    (visibleA t.1 t.2 w.2,setEntry t.1 z w.1))
    (fun w => matrixPrior (d+1) w.1 * prior (d+1) w.2)

def familyRight (d : Nat) (t : RawContext d) : RawRight d → ℝ :=
  push (visibleB t.1 t.2) (prior (d+1))

def family (d : Nat) : InputFamily (RawContext d) (RawLeft d) (RawRight d) where
  latent t := FiveLayers.location d t.1 * prior (d+1) t.2
  left := familyLeft d
  right _ := familyRight d
  latent_law := product_law (FiveLayers.location_law d) (prior_law _)
  left_law _z _t := push_isLaw _ (product_law (matrixPrior_law _) (prior_law _))
  right_law _z _t := push_isLaw _ (prior_law _)

variable {d : Nat} {R : Type}

theorem family_raw_eq (c : Ctx R d) (m : Config (d+1)) (z : Bool)
    (a : RawLeft d) (b : RawRight d) :
    (family d).raw z (c.2,m) (a,b) = rawFullLaw c m z (a.1,a.2,b) := by
  classical
  rw [← rawFullLaw_expect]
  change familyLeft d z (c.2,m) a * familyRight d (c.2,m) b = _
  unfold familyLeft familyRight
  rw [push, push, Finset.sum_filter, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hL (x : Config (d+1)) :
      (if (visibleA c.2 m x,setEntry c.2 z v) = a then matrixPrior (d+1) v * prior (d+1) x else 0) =
      matrixPrior (d+1) v * (prior (d+1) x * (if (visibleA c.2 m x,setEntry c.2 z v) = a then 1 else 0)) := by
    split <;> simp_all
  have hR (x : Config (d+1)) :
      (if visibleB c.2 m x = b then prior (d+1) x else 0) =
      prior (d+1) x * (if visibleB c.2 m x = b then 1 else 0) := by
    split <;> simp_all
  have hM (x : Config (d+1)) :
      prior (d+1) x * (matrixPrior (d+1) v *
        (if (visibleA c.2 m x,setEntry c.2 z v,visibleB c.2 m x) = (a.1,a.2,b) then 1 else 0)) =
      matrixPrior (d+1) v * (prior (d+1) x *
        (if (visibleA c.2 m x,setEntry c.2 z v,visibleB c.2 m x) = (a.1,a.2,b) then 1 else 0)) :=
    mul_left_comm _ _ _
  simp only [hL,hR,hM,← Finset.mul_sum,mul_assoc]
  apply congrArg (matrixPrior (d+1) v * ·)
  have h := marked_independent m
    (fun x => if (put c.2.1 c.2.2 (true,true) x,setEntry c.2 z v) = a then (1:ℝ) else 0)
    (fun x => if put c.2.1 c.2.2 (true,true) x = b then (1:ℝ) else 0)
  change (∑ x, prior (d+1) x * ((if (visibleA c.2 m x,setEntry c.2 z v) = a then 1 else 0) *
    (if visibleB c.2 m x = b then 1 else 0))) =
      (∑ x, prior (d+1) x * (if (visibleA c.2 m x,setEntry c.2 z v) = a then 1 else 0)) *
      (∑ x, prior (d+1) x * (if visibleB c.2 m x = b then 1 else 0)) at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ha : (visibleA c.2 m x,setEntry c.2 z v) = a <;>
    by_cases hb : visibleB c.2 m x = b
  all_goals
    simp_all [Prod.ext_iff]

def rawEquiv (d : Nat) : RawLeft d × RawRight d ≃ Raw d :=
  Equiv.prodAssoc _ _ _

theorem family_raw_push (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    (family d).raw z (c.2,m) = push (rawEquiv d).symm (rawFullLaw c m z) := by
  classical
  funext ⟨a,b⟩
  rw [family_raw_eq]
  unfold push
  rw [Finset.sum_filter]
  have he (u : Raw d) : (rawEquiv d).symm u = (a,b) ↔ u = (a.1,a.2,b) :=
    ((rawEquiv d).symm.eq_symm_apply).symm
  simp_rw [he]
  simp

variable {X Z P A B T : Type} [Fintype X] [Fintype Z]
  [Fintype R] [Fintype P] [Fintype A] [Fintype B] [Fintype T]

def oldProc (κ : LocalKernels R (RawLeft d) (RawRight d) X Z)
    (p : R → X → Z → P) (a : R → P → X → A) (b : R → P → Z → B)
    (hp : ∀ r, Rectangular (p r)) : Proc d R X Z P A B where
  f r x m := κ.f r (x,m)
  g := κ.g
  pre := p
  sendA := a
  sendB := b
  f_law r x m := κ.f_law r (x,m)
  g_law := κ.g_law
  rectangle := hp

variable (κ : LocalKernels R (RawLeft d) (RawRight d) X Z)
    (p : R → X → Z → P) (a : R → P → X → A) (b : R → P → Z → B)
    (hp : ∀ r, Rectangular (p r))

def contextReorder (R : Type) (d : Nat) : (RawContext d × R) ≃ (Ctx R d × Config (d+1)) where
  toFun u := ((u.2,u.1.1),u.1.2)
  invFun u := ((u.1.2,u.2),u.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] [Fintype P] [Fintype A] [Fintype B] [Fintype T] in
theorem family_mixture (q : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    mixture ((family d).raw z (c.2,m)) (κ.run q c.1) =
      mixture (rawFullLaw c m z) ((oldProc κ p a b hp).rawRun q c.1) := by
  classical
  funext y
  rw [family_raw_push c m z]
  unfold mixture
  rw [push_expect]
  rfl

omit [Fintype R] [Fintype P] [Fintype A] [Fintype B] in
theorem family_info (q : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) :
    infoBits ((family d).raw false (c.2,m)) (κ.run q c.1) =
      infoBits (rawFullLaw c m false) ((oldProc κ p a b hp).rawRun q c.1) := by
  classical
  rw [family_raw_push c m false,infoBits_push]
  rfl

omit [Fintype P] [Fintype A] [Fintype B] in
theorem family_budget (ν : R → ℝ) (q : R → X → Z → T) :
    (family d).budget κ ν q = (oldProc κ p a b hp).fullMarksBudget ν q := by
  unfold InputFamily.budget condInfoBits Proc.fullMarksBudget
  rw [← Equiv.sum_comp (contextReorder R d).symm]
  simp only [Fintype.sum_prod_type (α₁ := Ctx R d) (α₂ := Config (d+1)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
  change ((FiveLayers.location d c.2 * prior (d+1) m) * ν c.1) *
      infoBits ((family d).raw false (c.2,m)) (κ.run q c.1) = _
  rw [family_info κ p a b hp]
  unfold ctxLaw
  ring

omit [Fintype P] [Fintype A] [Fintype B] in
theorem family_tv (ν : R → ℝ) (hν : IsLaw ν) (q : R → X → Z → T) :
    tv ((family d).obs κ ν q false) ((family d).obs κ ν q true) =
      ∑ c : Ctx R d, ctxLaw ν c * (∑ m, prior (d+1) m *
        tv (mixture (rawFullLaw c m false) ((oldProc κ p a b hp).rawRun q c.1))
          (mixture (rawFullLaw c m true) ((oldProc κ p a b hp).rawRun q c.1))) := by
  rw [(family d).obs_tv κ ν hν,← Equiv.sum_comp (contextReorder R d).symm]
  simp only [Fintype.sum_prod_type (α₁ := Ctx R d) (α₂ := Config (d+1)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
  change ((FiveLayers.location d c.2 * prior (d+1) m) * ν c.1) *
    tv (mixture ((family d).raw false (c.2,m)) (κ.run q c.1))
       (mixture ((family d).raw true (c.2,m)) (κ.run q c.1)) = _
  rw [family_mixture κ p a b hp,family_mixture κ p a b hp]
  unfold ctxLaw
  ring

theorem lemma2_Hlast {d : Nat} (hd : 2 ≤ d) (L S : ℝ) :
    Hlast (family d) L S (30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d)) := by
  classical
  intro R X Z P A B _ _ _ _ _ _ ν κ p a b hν hp
  dsimp only
  intro hL hS
  let π := oldProc κ p a b hp
  let e : ((P × A) × B) ≃ P × A × B := Equiv.prodAssoc _ _ _
  have he : (fun r x z => e (π.full r x z)) =
      fun r x z => (p r x z,a r (p r x z) x,b r (p r x z) z) := rfl
  have hL' : π.fullMarksBudget ν π.pre ≤ L := by
    rw [← family_budget κ p a b hp]
    exact hL
  have hS' : π.fullMarksBudget ν π.full ≤ S := by
    rw [← family_budget κ p a b hp,← (family d).budget_equiv κ e ν π.full,he]
    exact hS
  rw [← he,(family d).obs_tv_equiv κ, family_tv κ p a b hp ν hν]
  exact π.lemma2_conditional hd hν hL' hS'

theorem lemma2_Hu_leaf {d : Nat} (hd : 2 ≤ d) (u i : Nat) (M : Nat → ℝ) :
    Hu (family d) u (i+1) M
      (30 * (Real.sqrt ((M i + u)/d) + Real.sqrt (M (i+1))/d + 1/Real.sqrt d)) :=
  Hu_of_Hlast (lemma2_Hlast hd (M i + u) (M (i+1)))

end
end Reach285.Base
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open Relation
variable {G : Type} {t : Nat}

def logicalArc (s : Shape) (a : Raw G t true s) (b : Raw G t false s)
    (x y : Logical G t s) : Prop :=
  Public G t s x y ∨ Private G t true s a x y ∨ Private G t false s b x y

abbrev LogicalReach (s : Shape) (a : Raw G t true s) (b : Raw G t false s) :=
  ReflTransGen (logicalArc s a b)

def Success : (s : Shape) → Raw G t true s → Raw G t false s → Prop
  | .leaf n,a,b => LogicalReach (.leaf n) a b (start (.leaf n)) (finish (.leaf n))
  | .fork A B,a,b => ∃ (g : G) (k l : Fin t),
      Success A (a.1 (g,k)) (b.1 (g,k)) ∧ Success B (a.2 (g,l)) (b.2 (g,l))

theorem success_logical (s : Shape) (a : Raw G t true s) (b : Raw G t false s)
    (h : Success s a b) : LogicalReach s a b (start s) (finish s) := by
  induction s with
  | leaf n => exact h
  | fork A B ia ib =>
    obtain ⟨g,k,l,hA,hB⟩ := h
    let liftL : Logical G t A → Logical G t (.fork A B) := fun x => .inr (.inl (g,k,x))
    let liftB : Logical G t B → Logical G t (.fork A B) := fun x => .inr (.inr (.inl (g,l,x)))
    let liftR : Logical G t A → Logical G t (.fork A B) := fun x => .inr (.inr (.inr (g,k,x)))
    have ha := ia _ _ hA
    have hb := ib _ _ hB
    have hl : LogicalReach (.fork A B) a b (liftL (start A)) (liftL (finish A)) :=
      ha.lift liftL (fun _ _ h => by
        rcases h with h|h|h
        · exact Or.inl (Public.insideL g k h)
        · exact Or.inr (Or.inl (Private.insideL a g k h))
        · exact Or.inr (Or.inr (Private.insideL b g k h)))
    have hm : LogicalReach (.fork A B) a b (liftB (start B)) (liftB (finish B)) :=
      hb.lift liftB (fun _ _ h => by
        rcases h with h|h|h
        · exact Or.inl (Public.insideB g l h)
        · exact Or.inr (Or.inl (Private.insideB a g l h))
        · exact Or.inr (Or.inr (Private.insideB b g l h)))
    have hr : LogicalReach (.fork A B) a b (liftR (start A)) (liftR (finish A)) :=
      ha.lift liftR (fun _ _ h => by
        rcases h with h|h|h
        · exact Or.inl (Public.insideR g k h)
        · exact Or.inr (Or.inl (Private.insideR a g k h))
        · exact Or.inr (Or.inr (Private.insideR b g k h)))
    have h1 : LogicalReach (.fork A B) a b (start (.fork A B)) (.inl (.l1 g)) :=
      .single (Or.inl (Public.parent (ParentArc.choose g)))
    have h2 := h1.tail (show logicalArc (.fork A B) a b _ (liftL (start A)) from Or.inl (Public.enterL A B g k))
    have h3 := (h2.trans hl).tail (show logicalArc (.fork A B) a b _ (.inl (.l4 g)) from Or.inl (Public.exitL A B g k))
    have h4 := h3.tail (show logicalArc (.fork A B) a b _ (.inl (.l5 g)) from Or.inl (Public.parent (ParentArc.leftKeep g)))
    have h5 := h4.tail (show logicalArc (.fork A B) a b _ (liftB (start B)) from Or.inl (Public.enterB A B g l))
    have h6 := (h5.trans hm).tail (show logicalArc (.fork A B) a b _ (.inl (.r8 g)) from Or.inl (Public.exitB A B g l))
    have h7 := h6.tail (show logicalArc (.fork A B) a b _ (.inl (.r9 g)) from Or.inl (Public.parent (ParentArc.rightKeep g)))
    have h8 := h7.tail (show logicalArc (.fork A B) a b _ (liftR (start A)) from Or.inl (Public.enterR A B g k))
    have h9 := (h8.trans hr).tail (show logicalArc (.fork A B) a b _ (.inl (.r12 g)) from Or.inl (Public.exitR A B g k))
    have h10 := h9.tail (show logicalArc (.fork A B) a b _ (.inl .t13) from Or.inl (Public.parent (ParentArc.merge g)))
    have h11 := h10.tail (show logicalArc (.fork A B) a b _ (.inl .t14) from Or.inl (Public.parent ParentArc.tail13))
    have h12 := h11.tail (show logicalArc (.fork A B) a b _ (.inl .t15) from Or.inl (Public.parent ParentArc.tail14))
    exact h12.tail (Or.inl (Public.parent ParentArc.tail15))

theorem reachable_rtc {n : Nat} {g : Graph n} {x y : Fin n} :
    reachable g x y ↔ ReflTransGen (fun a b => g a b = true) x y := by
  constructor
  · rintro ⟨vs,hend,hchain⟩
    induction vs generalizing x with
    | nil =>
      simp at hend
      subst y
      exact .refl
    | cons z zs ih =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hchain
      exact (ih hend ht).head he
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[],by simp [walk]⟩
    | head he h ih =>
      rename_i u v
      obtain ⟨vs,hend,hchain⟩ := ih
      exact ⟨v::vs,by exact ⟨hend,List.isChain_cons_cons.mpr ⟨he,hchain⟩⟩⟩

variable {H : Nat}

theorem logicalArc_graph (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)
    (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (x y : Logical (Dir H) t s)
    (h : logicalArc s a b x y) :
    graph hh S s W hW a b (embed hh S s W hW (physical hh S s (root 128) x))
      (embed hh S s W hW (physical hh S s (root 128) y)) = true := by
  apply (graph_on hh S s W hW _ _ _).mpr
  rcases h with h|h|h
  · exact Or.inl (Or.inl ⟨x,y,h,rfl,rfl⟩)
  · exact Or.inl (Or.inr ⟨x,y,h,rfl,rfl⟩)
  · exact Or.inr ⟨x,y,h,rfl,rfl⟩

theorem lemma7_forward (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)
    (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (h : Success s a b) : reachable (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) := by
  apply reachable_rtc.mpr
  exact (success_logical s a b h).lift
    (fun x => embed hh S s W hW (physical hh S s (root 128) x))
    (fun _ _ => logicalArc_graph hh S s W hW a b _ _)

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA Reweight Matching
open scoped Classical BigOperators
variable {G : Type} {t : Nat}

theorem public_left {n : Nat} (a : FiveLayers.Left n) (x y : BasePadded.Node n)
    (h : BasePadded.publicArc x y = true) : BasePadded.leftArc a x y = true := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [BasePadded.publicArc] at h
  all_goals exact h

theorem leaf_arc (n : Nat) (a : RawLeaf true n) (b : RawLeaf false n) (x y : BasePadded.Node n) :
    logicalArc (G := G) (t := t) (.leaf n) a b x y ↔
      (BasePadded.leftArc (leftView a.1 a.2) x y || BasePadded.rightArc (rightView b) x y) = true := by
  rw [Bool.or_eq_true_iff]
  constructor
  · rintro (h|h|h)
    · cases h with
      | leaf h => exact Or.inl (public_left _ _ _ h)
    · cases h with
      | leaf a h => exact Or.inl (by simp [leafInputArc] at h; exact h.1)
    · cases h with
      | leaf b h => exact Or.inr h
  · rintro (h|h)
    · cases hp : BasePadded.publicArc x y
      · exact Or.inr (Or.inl (Private.leaf a (by simp [leafInputArc,h,hp])))
      · exact Or.inl (Public.leaf hp)
    · exact Or.inr (Or.inr (Private.leaf b h))

theorem success_leaf (n : Nat) (a : RawLeaf true n) (b : RawLeaf false n) :
    Success (G := G) (t := t) (.leaf n) a b ↔
      reachable (BasePadded.graph (leftView a.1 a.2) (rightView b))
        (BasePadded.label n BasePadded.src) (BasePadded.label n BasePadded.dst) := by
  rw [reachable_rtc]
  constructor
  · intro h
    exact h.lift (BasePadded.label n) (fun x y he => by
      change BasePadded.graph (leftView a.1 a.2) (rightView b) (BasePadded.label n x) (BasePadded.label n y) = true
      rw [BasePadded.graph_on]
      exact (leaf_arc (G := G) (t := t) n a b x y).mp he)
  · intro h
    have he := h.lift (BasePadded.label n).symm (fun x y he => by
      apply (leaf_arc (G := G) (t := t) n a b _ _).mpr
      rwa [← BasePadded.graph_on,Equiv.apply_symm_apply,Equiv.apply_symm_apply])
    simpa [Function.onFun,Success,start,finish] using he

theorem base_raw_success (d : Nat) (z : Bool) (θ : Base.RawContext d) (a : Base.RawLeft d) (b : Base.RawRight d)
    (h : 0 < (Base.family d).raw z θ (a,b)) :
    Success (G := G) (t := t) (.leaf (d+1)) a b ↔ z = true := by
  let c : Base.Ctx Unit d := ((),θ.1)
  have he := Base.family_raw_eq c θ.2 z a b
  rw [he] at h
  unfold Base.Proc.rawFullLaw OutputGap.push at h
  have hn (w : MatrixIn (d+1) × Matching.Config (d+1)) :
      0 ≤ matrixPrior (d+1) w.1 * prior (d+1) w.2 :=
    mul_nonneg ((matrixPrior_law _).nonneg _) ((prior_law _).nonneg _)
  obtain ⟨w,hw,_⟩ := (Finset.sum_pos_iff_of_nonneg (fun w _ => hn w)).mp h
  have hw' := (Finset.mem_filter.mp hw).2
  have hraw := Base.rawFive_assemble θ.1 θ.2 w.2 w.1 z
  have hv := Base.rawFive_views θ.1 z (assemble θ.2 w.2 (matrixFlip w.1))
  change (visibleA θ.1 θ.2 w.2,setEntry θ.1 z w.1,visibleB θ.1 θ.2 w.2) = (a.1,a.2,b) at hw'
  rw [hraw,hw'] at hv
  apply (success_leaf (G := G) (t := t) _ a b).trans
  change leftView a.1 a.2 = _ ∧ rightView b = _ at hv
  rw [hv.1,hv.2]
  exact BasePadded.reachable_iff θ.1 z _

def Admissible : (s : Shape) → Raw G t true s → Raw G t false s → Prop
  | .leaf _,_,_ => True
  | .fork A B,a,b =>
    (∀ g k, Admissible A (a.1 (g,k)) (b.1 (g,k))) ∧
    (∀ g k, Admissible B (a.2 (g,k)) (b.2 (g,k))) ∧
    ∃ g₀, ∀ g, (∃ k, Success A (a.1 (g,k)) (b.1 (g,k))) ↔ g = g₀

inductive InputTree where
  | leaf (d : Nat)
  | fork (A B : InputTree)

def InputTree.shape : InputTree → Shape
  | .leaf d => .leaf (d+1)
  | .fork A B => .fork A.shape B.shape

instance rawLeafFinite (b : Bool) (n : Nat) : Fintype (RawLeaf b n) := by
  cases b
  · exact inferInstanceAs (Fintype (Matching.Config n))
  · exact inferInstanceAs (Fintype (Matching.Config n × MatrixIn n))

instance rawFinite (G : Type) [Fintype G] (t : Nat) (b : Bool) (s : Shape) :
    Fintype (Raw G t b s) := by
  induction s with
  | leaf n => exact rawLeafFinite b n
  | fork A B ia ib =>
    letI : Fintype (Raw G t b A) := ia
    letI : Fintype (Raw G t b B) := ib
    exact inferInstanceAs (Fintype (((G × Fin t) → Raw G t b A) × ((G × Fin t) → Raw G t b B)))

abbrev Mark (G : Type) (t : Nat) : InputTree → Type
  | .leaf d => Base.RawContext d
  | .fork A B => SelectFamily.Latent G (Fin t) (Fin t × (Fin t → Mark G t A)) (Mark G t B)

instance markFinite (G : Type) [Fintype G] (t : Nat) (s : InputTree) : Fintype (Mark G t s) := by
  induction s with
  | leaf d => exact inferInstanceAs (Fintype (Base.RawContext d))
  | fork A B ia ib =>
    letI : Fintype (Mark G t A) := ia
    letI : Fintype (Mark G t B) := ib
    exact inferInstanceAs (Fintype (SelectFamily.Latent G (Fin t)
      (Fin t × (Fin t → Mark G t A)) (Mark G t B)))

def flatten {G U V : Type} (t : Nat) :
    ((G → Fin t → U) × (G × Fin t → V)) ≃ ((G × Fin t → U) × (G × Fin t → V)) where
  toFun x := (fun k => x.1 k.1 k.2,x.2)
  invFun x := (fun g k => x.1 (g,k),x.2)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a,b⟩; rfl

def relabelFamily {Θ I J I' J' : Type} [Fintype Θ] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J') : InputFamily Θ I' J' where
  latent := D.latent
  left z θ a := D.left z θ (e.symm a)
  right z θ b := D.right z θ (f.symm b)
  latent_law := D.latent_law
  left_law z θ := ⟨fun _ => (D.left_law z θ).nonneg _,by
    rw [Equiv.sum_comp e.symm]; exact (D.left_law z θ).mass⟩
  right_law z θ := ⟨fun _ => (D.right_law z θ).nonneg _,by
    rw [Equiv.sum_comp f.symm]; exact (D.right_law z θ).mass⟩

set_option maxHeartbeats 2000000 in
def inputFamily [Fintype G] (hg : 0 < Fintype.card G) (ht : 0 < t) :
    (s : InputTree) → InputFamily (Mark G t s) (Raw G t true s.shape) (Raw G t false s.shape)
  | .leaf d => Base.family d
  | .fork A B =>
    relabelFamily (SelectFamily.family (OrFamily.family (inputFamily hg ht A) (by simpa using ht))
      (inputFamily hg ht B) hg (by simpa using ht)) (flatten t) (flatten t)

set_option maxHeartbeats 2000000 in
theorem prodMass_pos_factor {I X : Type} [Fintype I] (μ : I → X → ℝ) (x : I → X)
    (hn : ∀ i, 0 ≤ μ i (x i)) (h : 0 < Independent.prodMass μ x) (i : I) :
    0 < μ i (x i) := by
  by_contra! he
  have hz : μ i (x i) = 0 := le_antisymm he (hn i)
  have he' : Independent.prodMass μ x = 0 := by
    unfold Independent.prodMass
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  linarith

variable [Fintype G] (hg : 0 < Fintype.card G) (ht : 0 < t)

set_option maxHeartbeats 2000000 in
theorem fork_raw_support (A B : InputTree) (z : Bool) (θ : Mark G t (.fork A B))
    (a : Raw G t true (InputTree.fork A B).shape) (b : Raw G t false (InputTree.fork A B).shape)
    (h : 0 < (inputFamily hg ht (.fork A B)).raw z θ (a,b)) :
    (∀ g k, 0 < (inputFamily hg ht A).raw
      (OrFamily.active (θ.2.1 g).1 k (SelectFamily.selector θ.1.1 g))
      ((θ.2.1 g).2 k) (a.1 (g,k),b.1 (g,k))) ∧
    (∀ g k, 0 < (inputFamily hg ht B).raw (OrFamily.active θ.1 (g,k) z)
      (θ.2.2 (g,k)) (a.2 (g,k),b.2 (g,k))) := by
  let ht' : 0 < Fintype.card (Fin t) := by simpa using ht
  let D := inputFamily hg ht A
  let E := inputFamily hg ht B
  let O := OrFamily.family D ht'
  let qB : G × Fin t → Raw G t true B.shape × Raw G t false B.shape :=
    fun k => (a.2 k,b.2 k)
  let qA : G → (Fin t → Raw G t true A.shape) × (Fin t → Raw G t false A.shape) :=
    fun g => (fun k => a.1 (g,k),fun k => b.1 (g,k))
  have he := SelectFamily.raw_relabel O E hg ht' θ z (qB,qA)
  change 0 < (SelectFamily.family O E hg ht').raw z θ
    (SelectFamily.rawEquiv G (Fin t) _ _ _ _ (qB,qA)) at h
  rw [he] at h
  have hBnon (k : G × Fin t) : 0 ≤ SelectFamily.bLaws E θ.2.2 z θ.1 k (qB k) :=
    (E.raw_law _ _).nonneg _
  have hAnon (g : G) : 0 ≤ SelectFamily.aLaws O θ.1.1 θ.2.1 g (qA g) :=
    (O.raw_law _ _).nonneg _
  have hBn : 0 ≤ Independent.prodMass (SelectFamily.bLaws E θ.2.2 z θ.1) qB :=
    Finset.prod_nonneg fun i _ => hBnon i
  have hAn : 0 ≤ Independent.prodMass (SelectFamily.aLaws O θ.1.1 θ.2.1) qA :=
    Finset.prod_nonneg fun i _ => hAnon i
  obtain ⟨hBp,hAp⟩ : 0 < Independent.prodMass (SelectFamily.bLaws E θ.2.2 z θ.1) qB ∧
    0 < Independent.prodMass (SelectFamily.aLaws O θ.1.1 θ.2.1) qA := by
    rcases mul_pos_iff.mp h with h|h
    · exact h
    · linarith [h.1]
  constructor
  · intro g k
    have ha := prodMass_pos_factor _ _ hAnon hAp g
    change 0 < O.raw (SelectFamily.selector θ.1.1 g) (θ.2.1 g)
      (ChildSampling.arrayEquiv (Fin t) _ _ (fun i => (a.1 (g,i),b.1 (g,i)))) at ha
    rw [OrFamily.raw_relabel D ht'] at ha
    exact prodMass_pos_factor _ _ (fun i => (D.raw_law _ _).nonneg _) ha k
  · intro g k
    exact prodMass_pos_factor _ _ hBnon hBp (g,k)

set_option maxHeartbeats 2000000 in
theorem input_support (s : InputTree) (z : Bool) (θ : Mark G t s)
    (a : Raw G t true s.shape) (b : Raw G t false s.shape)
    (h : 0 < (inputFamily hg ht s).raw z θ (a,b)) :
    Admissible s.shape a b ∧ (Success s.shape a b ↔ z = true) := by
  induction s generalizing z with
  | leaf d => exact ⟨True.intro,base_raw_success d z θ a b h⟩
  | fork A B ia ib =>
    obtain ⟨ha,hb⟩ := fork_raw_support hg ht A B z θ a b h
    have hA (g : G) (k : Fin t) :=
      ia _ ((θ.2.1 g).2 k) (a.1 (g,k)) (b.1 (g,k)) (ha g k)
    have hB (g : G) (k : Fin t) :=
      ib _ (θ.2.2 (g,k)) (a.2 (g,k)) (b.2 (g,k)) (hb g k)
    have hgroup (g : G) : (∃ k, Success A.shape (a.1 (g,k)) (b.1 (g,k))) ↔ g = θ.1.1 := by
      constructor
      · rintro ⟨k,hk⟩
        have he := (hA g k).2.mp hk
        unfold OrFamily.active SelectFamily.selector at he
        split at he
        · simpa using he
        · contradiction
      · intro he
        subst g
        exact ⟨(θ.2.1 θ.1.1).1,(hA θ.1.1 (θ.2.1 θ.1.1).1).2.mpr
          (by simp [OrFamily.active,SelectFamily.selector])⟩
    refine ⟨⟨fun g k => (hA g k).1,fun g k => (hB g k).1,θ.1.1,hgroup⟩,?_⟩
    constructor
    · rintro ⟨g,k,l,hk,hl⟩
      have he := (hB g l).2.mp hl
      unfold OrFamily.active at he
      split at he
      · exact he
      · contradiction
    · intro hz
      obtain ⟨k,hk⟩ := (hgroup θ.1.1).mpr rfl
      exact ⟨θ.1.1,k,θ.1.2,hk,(hB θ.1.1 θ.1.2).2.mpr (by simp [OrFamily.active,hz])⟩

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

def Trace.pointsWith (tr : Trace hh S (.fork A B))
    (a : Bridge H 2 (tr.Pt 1) (tr.Pt 2) (tr.Pt (length A+2)) (tr.Pt (length A+3)))
    (b : Bridge H 6 (tr.Pt (length A+4)) (tr.Pt (length A+5))
      (tr.Pt (length A+length B+5)) (tr.Pt (length A+length B+6)))
    (c : Bridge H 10 (tr.Pt (length A+length B+7)) (tr.Pt (length A+length B+8))
      (tr.Pt (2*length A+length B+8)) (tr.Pt (2*length A+length B+9))) : Nat → Point
  | 0 => tr.Pt 0
  | 1 => tr.Pt 1
  | 2 => a.virtualL
  | 3 => a.virtualR
  | 4 => tr.Pt (length A+3)
  | 5 => tr.Pt (length A+4)
  | 6 => b.virtualL
  | 7 => b.virtualR
  | 8 => tr.Pt (length A+length B+6)
  | 9 => tr.Pt (length A+length B+7)
  | 10 => c.virtualL
  | 11 => c.virtualR
  | 12 => tr.Pt (2*length A+length B+9)
  | 13 => tr.Pt (2*length A+length B+10)
  | 14 => tr.Pt (2*length A+length B+11)
  | 15 => tr.Pt (2*length A+length B+12)
  | _ => tr.Pt (length (.fork A B))

theorem lemma6_any_bridges (tr : Trace hh S (.fork A B))
    (a : Bridge H 2 (tr.Pt 1) (tr.Pt 2) (tr.Pt (length A+2)) (tr.Pt (length A+3)))
    (b : Bridge H 6 (tr.Pt (length A+4)) (tr.Pt (length A+5))
      (tr.Pt (length A+length B+5)) (tr.Pt (length A+length B+6)))
    (c : Bridge H 10 (tr.Pt (length A+length B+7)) (tr.Pt (length A+length B+8))
      (tr.Pt (2*length A+length B+8)) (tr.Pt (2*length A+length B+9)))
    (V : Vec 128) :
    Geo.sq ((tr.Pt (length (.fork A B))).1-(tr.Pt 0).1-scale 16 V) ≤
      32*E 16 V (tr.Pt 0) (tr.Pt (length (.fork A B))) ∧
    (E 16 V (tr.Pt 0) (tr.Pt (length (.fork A B))) = 0 →
      ∀ i < 16, err V (tr.pointsWith a b c i) (tr.pointsWith a b c (i+1)) = 0) := by
  have h0 := tr.ordinary 0 (by simp [OrdinaryLayer])
  have h4 := tr.ordinary (length A+3) (by simp [OrdinaryLayer])
  have h8 := tr.ordinary (length A+length B+6) (by simp [OrdinaryLayer])
  have h12 := tr.ordinary (2*length A+length B+9) (by simp [OrdinaryLayer])
  have h13 := tr.ordinary (2*length A+length B+10) (by simp [OrdinaryLayer])
  have h14 := tr.ordinary (2*length A+length B+11) (by simp [OrdinaryLayer])
  have h15 := tr.ordinary (2*length A+length B+12) (by simp [OrdinaryLayer])
  have hl := a.weighted hh (by decide) V (fun W => by
    have h := (lemma6 tr.left W).1
    simpa [Trace.Pt,Trace.left,projL,Nat.add_comm 2] using h)
  have hb := b.weighted hh (by decide) V (fun W => by
    have h := (lemma6 tr.middle W).1
    simpa [Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
  have hr := c.weighted hh (by decide) V (fun W => by
    have h := (lemma6 tr.right W).1
    have he : length A+length B+8+length A = 2*length A+length B+8 := by omega
    simpa [Trace.Pt,Trace.right,projR,he] using h)
  have hL : BridgeCharge V (tr.pointsWith a b c) 2 := hl
  have hB : BridgeCharge V (tr.pointsWith a b c) 6 := hb
  have hR : BridgeCharge V (tr.pointsWith a b c) 10 := hr
  have h15' : Ordinary (tr.pointsWith a b c 15) (tr.pointsWith a b c 16) := by
    change Ordinary (tr.Pt (2*length A+length B+12)) (tr.Pt (length (.fork A B)))
    have he : length (.fork A B) = 2*length A+length B+12+1 := by simp [length]; omega
    rwa [he]
  exact coarse_chain V (tr.pointsWith a b c) h0 h4 h8 h12 h13 h14 h15' hL hB hR

theorem zero_positions (V : Vec 128) (pt : Nat → Point) (n : Nat)
    (h : ∀ i < n, err V (pt i) (pt (i+1)) = 0) :
    ∀ i ≤ n, (pt i).1 = (pt 0).1+scale i V := by
  intro i hi
  induction i with
  | zero => funext i; simp [scale]
  | succ i ih =>
    have he := h i (by omega)
    unfold err at he
    have e : (pt (i+1)).1 = (pt i).1+V := by
      have he' := sub_eq_zero.mp he
      simpa [add_comm] using (eq_add_of_sub_eq he')
    rw [e,ih (by omega)]
    funext j
    simp [scale]
    ring

theorem Bridge.zero_velocity {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)
    (hj : 1 ≤ j) (V : Vec 128)
    (hL : err V x br.virtualL = 0) (hR : err V br.virtualR y = 0) :
    br.fL.V = V ∧ br.fR.V = V := by
  rw [br.left_err hj V] at hL
  rw [br.right_err V] at hR
  exact ⟨sub_eq_zero.mp hL,sub_eq_zero.mp hR⟩

theorem Bridge.zero_parent_initial {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)
    (hj : 1 ≤ j) (f : Frame 128)
    (hL : err f.V x br.virtualL = 0) (hR : err f.V br.virtualR y = 0)
    (hPL : br.virtualL.1 = pos f j) (hPR : br.virtualR.1 = pos f (j+1)) :
    br.fL.P = f.P ∧ br.fL.V = f.V ∧ br.fR.P = f.P ∧ br.fR.V = f.V := by
  have h := br.zero_velocity hj f.V hL hR
  exact ⟨pos_cancel h.1 hPL,h.1,pos_cancel h.2 hPR,h.2⟩

theorem Bridge.matching_zero {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)
    (hh : 0 < H) (hf : br.fL = br.fR) (hv : br.vL = br.vR)
    (hFibre : ip (vec br.vR) (vec br.YR) = ip (vec br.vR) (vec br.YL))
    (hchild : ∀ W : Vec 128, Geo.sq (b.1-a.1-scale 16 W) ≤ 32*E 16 W a b) :
    E 16 (scale (R H) br.fL.V+vec br.vL) a b = 0 ∧ br.YL = br.YR := by
  have hp : br.ends.err br.fL.V = 0 := by
    change pos br.fR (j+1)-pos br.fL j-br.fL.V = 0
    rw [← hf,pos_next]; abel
  have hpa : br.ends.parentE br.fL.V = 0 := by
    change E 1 br.fL.V (point br.fL j) (point br.fR (j+1)) = 0
    rw [← hf,(ordinary_point br.fL j).energy]
    have he : err br.fL.V (point br.fL j) (point br.fL (j+1)) = 0 := by
      simp only [err,point,pos_next]; abel
    simp [he,Geo.sq]
  have hch : Geo.sq (br.ends.childR-br.ends.childL-scale 16 (scale (R H) br.fL.V+vec br.ends.vR)) ≤
      32*br.ends.childE (scale (R H) br.fL.V+vec br.ends.vR) := by
    change Geo.sq ((br.ends.childR,br.ends.timeR).1-(br.ends.childL,br.ends.timeL).1-
      scale 16 (scale (R H) br.fL.V+vec br.ends.vR)) ≤
      32*E 16 (scale (R H) br.fL.V+vec br.ends.vR) (br.ends.childL,br.ends.timeL) (br.ends.childR,br.ends.timeR)
    rw [← br.child_points.1,← br.child_points.2]
    exact hchild _
  have he := br.ends.same_candidate hh br.fL.V hp rfl (congrArg Frame.V hf.symm) hpa hFibre hch
  refine ⟨?_,he.2.symm⟩
  have h := he.1
  change E 16 (scale (R H) br.fL.V+vec br.vR) (br.ends.childL,br.ends.timeL) (br.ends.childR,br.ends.timeR) = 0 at h
  rw [← br.child_points.1,← br.child_points.2,← hv] at h
  exact h

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo Relation
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {s A B : Shape}

structure Copy (H t : Nat) (s : Shape) where
  f : Frame 128
  a : Raw (Dir H) t true s
  b : Raw (Dir H) t false s

def Coherent (C : Set (Copy H t s)) : Prop :=
  ∀ c c', c ∈ C → c' ∈ C → c.f.P = c'.f.P → c.f.V = c'.f.V → c = c'

def GoodCopies (C : Set (Copy H t s)) : Prop :=
  ∀ c ∈ C, Admissible s c.a c.b

def Copy.childA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H) (k : Fin t)
    (c : Copy H t (.fork A B)) : Copy H t A :=
  ⟨descendA hh S c.f j k,c.a.1 (g,k),c.b.1 (g,k)⟩

def Copy.childB (S : Fibres 128 H t) (g : Dir H) (k : Fin t)
    (c : Copy H t (.fork A B)) : Copy H t B :=
  ⟨descendB S c.f g k,c.a.2 (g,k),c.b.2 (g,k)⟩

def copiesA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H) (C : Set (Copy H t (.fork A B))) :
    Set (Copy H t A) := {c | ∃ d ∈ C, ∃ k, d.childA hh S j g k = c}

def copiesB (S : Fibres 128 H t) (C : Set (Copy H t (.fork A B))) :
    Set (Copy H t B) := {c | ∃ d ∈ C, ∃ g k, d.childB S g k = c}

theorem coherentA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H)
    {C : Set (Copy H t (.fork A B))} (hC : Coherent C) :
    Coherent (copiesA hh S j g C) := by
  intro c c' hc hc' hp hv
  obtain ⟨d,hd,k,rfl⟩ := hc
  obtain ⟨e,he,l,rfl⟩ := hc'
  have h := decode_child_initial hh hv hp
  have hde := hC d e hd he h.1 h.2.1
  have hkl := S.injective _ h.2.2.2
  subst e
  subst l
  rfl

theorem coherentB (hh : 0 < H) (S : Fibres 128 H t) {C : Set (Copy H t (.fork A B))}
    (hC : Coherent C) : Coherent (copiesB S C) := by
  intro c c' hc hc' hp hv
  obtain ⟨d,hd,g,k,rfl⟩ := hc
  obtain ⟨e,he,g',l,rfl⟩ := hc'
  have h := decode_child_initial hh hv hp
  have hde := hC d e hd he h.1 h.2.1
  have hgg : g = g' := h.2.2.1
  subst g'
  have hkl := S.injective _ h.2.2.2
  subst e
  subst l
  rfl

theorem goodCopiesA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H)
    {C : Set (Copy H t (.fork A B))} (hC : GoodCopies C) :
    GoodCopies (copiesA hh S j g C) := by
  rintro c ⟨d,hd,k,rfl⟩
  exact (hC d hd).1 g k

theorem goodCopiesB (S : Fibres 128 H t) {C : Set (Copy H t (.fork A B))} (hC : GoodCopies C) :
    GoodCopies (copiesB S C) := by
  rintro c ⟨d,hd,g,k,rfl⟩
  exact (hC d hd).2.1 g k

def MixedStep (hh : 0 < H) (S : Fibres 128 H t) (C : Set (Copy H t s)) (x y : Key H s) : Prop :=
  ∃ c ∈ C, ∃ u v : Logical (Dir H) t s,
    logicalArc s c.a c.b u v ∧ key hh S s c.f u = x ∧ key hh S s c.f v = y

theorem MixedStep.geometry {C : Set (Copy H t s)} {x y : Key H s} (h : MixedStep hh S C x y) :
    Step hh S s x y := by
  obtain ⟨c,hc,u,v,he,rfl,rfl⟩ := h
  rcases he with h|h|h
  · exact h.step hh S c.f
  · exact h.step hh S c.f
  · exact h.step hh S c.f

structure MixedTrace (hh : 0 < H) (S : Fibres 128 H t) (C : Set (Copy H t s)) where
  geom : Trace hh S s
  rawSteps : ∀ i < length s, MixedStep hh S C (geom.run i) (geom.run (i+1))

theorem lemma7_leaf_reverse {n : Nat} {C : Set (Copy H t (.leaf n))}
    (hC : Coherent C) (c : Copy H t (.leaf n)) (hc : c ∈ C)
    (tr : MixedTrace hh S C) (hstart : tr.geom.run 0 = startKey (.leaf n) c.f)
    (hz : E 16 c.f.V (tr.geom.Pt 0) (tr.geom.Pt 16) = 0) :
    Success (.leaf n) c.a c.b := by
  have h := (lemma6 tr.geom c.f.V).2 hz
  have hpos := zero_positions c.f.V tr.geom.Pt 16 h
  have h0 : (tr.geom.Pt 0).1 = c.f.P := by
    simp [Trace.Pt,hstart,startKey,atPlace,time_start,pos]
    funext i; simp [scale]
  have hp (i : Nat) (hi : i ≤ 16) : (tr.geom.Pt i).1 = pos c.f i := by
    rw [hpos i hi,h0,pos]
  have hstep (i : Nat) (hi : i < 16) :
      logicalArc (.leaf n) c.a c.b (tr.geom.run i).1 (tr.geom.run (i+1)).1 := by
    obtain ⟨d,hd,u,v,he,hu,hv⟩ := tr.rawSteps i hi
    have hs : BasePadded.stage u = i := by
      have hh := congrArg (fun k : Key H (.leaf n) => layer (.leaf n) k.1) hu
      rw [tr.geom.layers i hi.le] at hh
      exact hh
    have ht : BasePadded.stage v = i+1 := by
      have hh := congrArg (fun k : Key H (.leaf n) => layer (.leaf n) k.1) hv
      rw [tr.geom.layers (i+1) (by simp [length]; omega)] at hh
      exact hh
    have hpu : pos d.f i = pos c.f i := by
      have hh := congrArg (fun k : Key H (.leaf n) => k.2.1) hu
      change pos d.f (BasePadded.stage u) = (tr.geom.Pt i).1 at hh
      rwa [hs,hp i hi.le] at hh
    have hpv : pos d.f (i+1) = pos c.f (i+1) := by
      have hh := congrArg (fun k : Key H (.leaf n) => k.2.1) hv
      change pos d.f (BasePadded.stage v) = (tr.geom.Pt (i+1)).1 at hh
      rwa [ht,hp (i+1) (by omega)] at hh
    have hvel : d.f.V = c.f.V := by rwa [pos_next,pos_next,hpu,add_right_inj] at hpv
    have heq := hC d c hd hc (pos_cancel hvel hpu) hvel
    subst d
    have heU := congrArg Prod.fst hu
    have heV := congrArg Prod.fst hv
    change u = (tr.geom.run i).1 at heU
    change v = (tr.geom.run (i+1)).1 at heV
    rwa [heU,heV] at he
  have hreach (i : Nat) (hi : i ≤ 16) :
      LogicalReach (.leaf n) c.a c.b (tr.geom.run 0).1 (tr.geom.run i).1 := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail (hstep i (by omega))
  have he := hreach 16 le_rfl
  have hs := tr.geom.layers 0 (by simp [length])
  have ht := tr.geom.layers 16 (by simp [length])
  have hs' := (layer_zero (.leaf n) (tr.geom.run 0).1).mp hs
  have ht' := (layer_last (.leaf n) (tr.geom.run 16).1).mp ht
  rw [hs',ht'] at he
  exact he

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

inductive MixedClass (hh : 0 < H) (S : Fibres 128 H t) (C : Set (Copy H t (.fork A B))) :
    Key H (.fork A B) → Key H (.fork A B) → Prop
  | parent (c : Copy H t (.fork A B)) (hc : c ∈ C) {x y : Parent (Dir H)} (h : ParentArc x y) :
      MixedClass hh S C (parentPoint x c.f) (parentPoint y c.f)
  | enterL (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (parentPoint (.l1 g) c.f) (liftL g (startKey A (c.childA hh S 2 g k).f))
  | exitL (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (liftL g (finishKey A (c.childA hh S 2 g k).f)) (parentPoint (.l4 g) c.f)
  | enterB (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (parentPoint (.l5 g) c.f) (liftB (startKey B (c.childB S g k).f))
  | exitB (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (liftB (finishKey B (c.childB S g k).f)) (parentPoint (.r8 g) c.f)
  | enterR (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (parentPoint (.r9 g) c.f) (liftR g (startKey A (c.childA hh S 10 g k).f))
  | exitR (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (liftR g (finishKey A (c.childA hh S 10 g k).f)) (parentPoint (.r12 g) c.f)
  | insideL (g : Dir H) {x y : Key H A} (h : MixedStep hh S (copiesA hh S 2 g C) x y) :
      MixedClass hh S C (liftL g x) (liftL g y)
  | insideB {x y : Key H B} (h : MixedStep hh S (copiesB S C) x y) :
      MixedClass hh S C (liftB x) (liftB y)
  | insideR (g : Dir H) {x y : Key H A} (h : MixedStep hh S (copiesA hh S 10 g C) x y) :
      MixedClass hh S C (liftR g x) (liftR g y)

theorem MixedStep.classify {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedStep hh S C x y) : MixedClass hh S C x y := by
  obtain ⟨c,hc,u,v,he,rfl,rfl⟩ := h
  rcases he with h|h|h
  · cases h with
    | parent h => exact .parent c hc h
    | enterL A B g k =>
      have h := MixedClass.enterL (hh := hh) (S := S) c hc g k
      rw [← key_start hh S] at h
      exact h
    | exitL A B g k =>
      have h := MixedClass.exitL (hh := hh) (S := S) c hc g k
      rw [← key_finish hh S] at h
      exact h
    | enterB A B g k =>
      have h := MixedClass.enterB (hh := hh) (S := S) c hc g k
      rw [← key_start hh S] at h
      exact h
    | exitB A B g k =>
      have h := MixedClass.exitB (hh := hh) (S := S) c hc g k
      rw [← key_finish hh S] at h
      exact h
    | enterR A B g k =>
      have h := MixedClass.enterR (hh := hh) (S := S) c hc g k
      rw [← key_start hh S] at h
      exact h
    | exitR A B g k =>
      have h := MixedClass.exitR (hh := hh) (S := S) c hc g k
      rw [← key_finish hh S] at h
      exact h
    | insideL g k h =>
      exact MixedClass.insideL g ⟨c.childA hh S 2 g k,⟨c,hc,k,rfl⟩,_,_,Or.inl h,rfl,rfl⟩
    | insideB g k h =>
      exact MixedClass.insideB ⟨c.childB S g k,⟨c,hc,g,k,rfl⟩,_,_,Or.inl h,rfl,rfl⟩
    | insideR g k h =>
      exact MixedClass.insideR g ⟨c.childA hh S 10 g k,⟨c,hc,k,rfl⟩,_,_,Or.inl h,rfl,rfl⟩
  · cases h with
    | insideL a g k h =>
      exact MixedClass.insideL g ⟨c.childA hh S 2 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inl h),rfl,rfl⟩
    | insideB a g k h =>
      exact MixedClass.insideB ⟨c.childB S g k,⟨c,hc,g,k,rfl⟩,_,_,Or.inr (Or.inl h),rfl,rfl⟩
    | insideR a g k h =>
      exact MixedClass.insideR g ⟨c.childA hh S 10 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inl h),rfl,rfl⟩
  · cases h with
    | insideL a g k h =>
      exact MixedClass.insideL g ⟨c.childA hh S 2 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inr h),rfl,rfl⟩
    | insideB a g k h =>
      exact MixedClass.insideB ⟨c.childB S g k,⟨c,hc,g,k,rfl⟩,_,_,Or.inr (Or.inr h),rfl,rfl⟩
    | insideR a g k h =>
      exact MixedClass.insideR g ⟨c.childA hh S 10 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inr h),rfl,rfl⟩

theorem MixedClass.projectL {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedClass hh S C x y) (h1 : 2 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+2) :
    ∃ g, x = liftL g (projL x) ∧ y = liftL g (projL y) ∧
      MixedStep hh S (copiesA hh S 2 g C) (projL x) (projL y) := by
  cases h with
  | insideL g h => exact ⟨g,rfl,rfl,h⟩
  | parent c hc he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2; omega

theorem MixedClass.projectB {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedClass hh S C x y) (h1 : length A+5 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+5+length B) :
    MixedStep hh S (copiesB S C) (projB x) (projB y) := by
  cases h with
  | insideB h => exact h
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | parent c hc he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2; omega

theorem MixedClass.projectR {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedClass hh S C x y) (h1 : length A+length B+8 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < 2*length A+length B+8) :
    ∃ g, x = liftR g (projR x) ∧ y = liftR g (projR y) ∧
      MixedStep hh S (copiesA hh S 10 g C) (projR x) (projR y) := by
  cases h with
  | insideR g h => exact ⟨g,rfl,rfl,h⟩
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | insideB h =>
    rename_i x y
    have := layer_le B x.1
    simp [liftB,layer] at h1
    omega
  | parent c hc he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2; omega

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
variable {C : Set (Copy H t (.fork A B))}

theorem liftL_group {g g' : Dir H} {x y : Key H A} (h : (liftL (B := B) g x) = liftL g' y) :
    g = g' := by
  have he := congrArg (fun k : Key H (.fork A B) => k.1) h
  simp only [liftL,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
  exact he.1

theorem liftR_group {g g' : Dir H} {x y : Key H A} (h : (liftR (B := B) g x) = liftR g' y) :
    g = g' := by
  have he := congrArg (fun k : Key H (.fork A B) => k.1) h
  simp only [liftR,Sum.inr.injEq,Prod.mk.injEq] at he
  exact he.1

theorem MixedTrace.left_group (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run 2 = liftL g (projL (tr.geom.run 2))) :
    ∀ i ≤ length A, tr.geom.run (2+i) = liftL g (projL (tr.geom.run (2+i))) := by
  intro i hi
  induction i with
  | zero => exact hg
  | succ i ih =>
    have hl := tr.geom.layers (2+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (2+i) (by simp [length]; omega)).classify.projectL
      (by omega) (by omega)
    have he := liftL_group (hx.symm.trans (ih (by omega)))
    subst g'
    exact hy

theorem MixedTrace.right_group (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run (length A+length B+8) = liftR g (projR (tr.geom.run (length A+length B+8)))) :
    ∀ i ≤ length A, tr.geom.run (length A+length B+8+i) =
      liftR g (projR (tr.geom.run (length A+length B+8+i))) := by
  intro i hi
  induction i with
  | zero => exact hg
  | succ i ih =>
    have hl := tr.geom.layers (length A+length B+8+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (length A+length B+8+i) (by simp [length]; omega)).classify.projectR
      (by omega) (by omega)
    have he := liftR_group (hx.symm.trans (ih (by omega)))
    subst g'
    exact hy

def MixedTrace.leftOf (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run 2 = liftL g (projL (tr.geom.run 2))) :
    MixedTrace hh S (copiesA hh S 2 g C) where
  geom := tr.geom.left
  rawSteps i hi := by
    have hl := tr.geom.layers (2+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (2+i) (by simp [length]; omega)).classify.projectL
      (by omega) (by omega)
    have he := liftL_group (hx.symm.trans (tr.left_group g hg i hi.le))
    subst g'
    exact h

def MixedTrace.middleOf (tr : MixedTrace hh S C) : MixedTrace hh S (copiesB S C) where
  geom := tr.geom.middle
  rawSteps i hi := by
    have hl := tr.geom.layers (length A+5+i) (by simp [length]; omega)
    exact (tr.rawSteps (length A+5+i) (by simp [length]; omega)).classify.projectB
      (by omega) (by omega)

def MixedTrace.rightOf (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run (length A+length B+8) = liftR g (projR (tr.geom.run (length A+length B+8)))) :
    MixedTrace hh S (copiesA hh S 10 g C) where
  geom := tr.geom.right
  rawSteps i hi := by
    have hl := tr.geom.layers (length A+length B+8+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (length A+length B+8+i) (by simp [length]; omega)).classify.projectR
      (by omega) (by omega)
    have he := liftR_group (hx.symm.trans (tr.right_group g hg i hi.le))
    subst g'
    exact h

theorem MixedClass.keepL {x y : Key H (.fork A B)} (h : MixedClass hh S C x y)
    (g g' : Dir H) (hx : x.1 = .inl (.l4 g)) (hy : y.1 = .inl (.l5 g')) : g = g' := by
  cases h with
  | parent c hc h =>
    cases h <;> simp [parentPoint,atPlace] at hx hy <;> exact hx.symm.trans hy
  | _ => simp [parentPoint,atPlace,liftL,liftB,liftR] at hx hy

theorem MixedClass.keepR {x y : Key H (.fork A B)} (h : MixedClass hh S C x y)
    (g g' : Dir H) (hx : x.1 = .inl (.r8 g)) (hy : y.1 = .inl (.r9 g')) : g = g' := by
  cases h with
  | parent c hc h =>
    cases h <;> simp [parentPoint,atPlace] at hx hy <;> exact hx.symm.trans hy
  | _ => simp [parentPoint,atPlace,liftL,liftB,liftR] at hx hy

theorem MixedTrace.enterL (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (1) = parentPoint (.l1 g) c.f ∧
      tr.geom.run ((1)+1) = liftL g (startKey A (c.childA hh S 2 g k).f) := by
  have hl := tr.geom.layers (1) (by simp [length]; omega)
  have h := (tr.rawSteps (1) (by simp [length]; omega)).classify
  generalize tr.geom.run (1) = x at h hl ⊢
  generalize tr.geom.run ((1)+1) = y at h ⊢
  cases h with
  | enterL c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.exitL (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+2) = liftL g (finishKey A (c.childA hh S 2 g k).f) ∧
      tr.geom.run ((length A+2)+1) = parentPoint (.l4 g) c.f := by
  have hl := tr.geom.layers (length A+2) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+2) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+2) = x at h hl ⊢
  generalize tr.geom.run ((length A+2)+1) = y at h ⊢
  cases h with
  | exitL c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.enterB (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+4) = parentPoint (.l5 g) c.f ∧
      tr.geom.run ((length A+4)+1) = liftB (startKey B (c.childB S g k).f) := by
  have hl := tr.geom.layers (length A+4) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+4) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+4) = x at h hl ⊢
  generalize tr.geom.run ((length A+4)+1) = y at h ⊢
  cases h with
  | enterB c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.exitB (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+length B+5) = liftB (finishKey B (c.childB S g k).f) ∧
      tr.geom.run ((length A+length B+5)+1) = parentPoint (.r8 g) c.f := by
  have hl := tr.geom.layers (length A+length B+5) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+length B+5) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+length B+5) = x at h hl ⊢
  generalize tr.geom.run ((length A+length B+5)+1) = y at h ⊢
  cases h with
  | exitB c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.enterR (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+length B+7) = parentPoint (.r9 g) c.f ∧
      tr.geom.run ((length A+length B+7)+1) = liftR g (startKey A (c.childA hh S 10 g k).f) := by
  have hl := tr.geom.layers (length A+length B+7) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+length B+7) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+length B+7) = x at h hl ⊢
  generalize tr.geom.run ((length A+length B+7)+1) = y at h ⊢
  cases h with
  | enterR c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.exitR (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (2*length A+length B+8) = liftR g (finishKey A (c.childA hh S 10 g k).f) ∧
      tr.geom.run ((2*length A+length B+8)+1) = parentPoint (.r12 g) c.f := by
  have hl := tr.geom.layers (2*length A+length B+8) (by simp [length]; omega)
  have h := (tr.rawSteps (2*length A+length B+8) (by simp [length]; omega)).classify
  generalize tr.geom.run (2*length A+length B+8) = x at h hl ⊢
  generalize tr.geom.run ((2*length A+length B+8)+1) = y at h ⊢
  cases h with
  | exitR c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t}

set_option maxHeartbeats 4000000 in
theorem lemma7_mixed (s : Shape) (C : Set (Copy H t s))
    (hC : Coherent C) (hGood : GoodCopies C) (c : Copy H t s) (hc : c ∈ C)
    (tr : MixedTrace hh S C) (hstart : tr.geom.run 0 = startKey s c.f)
    (hz : E 16 c.f.V (tr.geom.Pt 0) (tr.geom.Pt (length s)) = 0) :
    Success s c.a c.b := by
  induction s with
  | leaf n => exact lemma7_leaf_reverse hC c hc tr hstart hz
  | fork A B ia ib =>
    obtain ⟨cL,hcL,gL,kL,hL1,hL2⟩ := tr.enterL
    obtain ⟨cL',hcL',gL',kL',hL3,hL4⟩ := tr.exitL
    obtain ⟨cB,hcB,gB,kB,hB1,hB2⟩ := tr.enterB
    obtain ⟨cB',hcB',gB',kB',hB3,hB4⟩ := tr.exitB
    obtain ⟨cR,hcR,gR,kR,hR1,hR2⟩ := tr.enterR
    obtain ⟨cR',hcR',gR',kR',hR3,hR4⟩ := tr.exitR
    let brL : Bridge H 2 (tr.geom.Pt 1) (tr.geom.Pt 2)
        (tr.geom.Pt (length A+2)) (tr.geom.Pt (length A+3)) :=
      ⟨cL.f,cL'.f,zeroDigit hh,zeroDigit hh,S.pick (zeroDigit hh) kL,S.pick (zeroDigit hh) kL',
        congrArg Prod.snd hL1,
        by simpa [Trace.Pt,liftL,startKey,atPlace,time_start,Copy.childA,descendA,point] using congrArg Prod.snd hL2,
        by simpa [Trace.Pt,liftL,finishKey,atPlace,time_finish,Copy.childA,descendA,point] using congrArg Prod.snd hL3,
        congrArg Prod.snd hL4⟩
    let brB : Bridge H 6 (tr.geom.Pt (length A+4)) (tr.geom.Pt (length A+5))
        (tr.geom.Pt (length A+length B+5)) (tr.geom.Pt (length A+length B+6)) :=
      ⟨cB.f,cB'.f,gB,gB',S.pick gB kB,S.pick gB' kB',
        congrArg Prod.snd hB1,
        by simpa [Trace.Pt,liftB,startKey,atPlace,time_start,Copy.childB,descendB,point] using congrArg Prod.snd hB2,
        by simpa [Trace.Pt,liftB,finishKey,atPlace,time_finish,Copy.childB,descendB,point] using congrArg Prod.snd hB3,
        congrArg Prod.snd hB4⟩
    let brR : Bridge H 10 (tr.geom.Pt (length A+length B+7)) (tr.geom.Pt (length A+length B+8))
        (tr.geom.Pt (2*length A+length B+8)) (tr.geom.Pt (2*length A+length B+9)) :=
      ⟨cR.f,cR'.f,zeroDigit hh,zeroDigit hh,S.pick (zeroDigit hh) kR,S.pick (zeroDigit hh) kR',
        congrArg Prod.snd hR1,
        by simpa [Trace.Pt,liftR,startKey,atPlace,time_start,Copy.childA,descendA,point] using congrArg Prod.snd hR2,
        by simpa [Trace.Pt,liftR,finishKey,atPlace,time_finish,Copy.childA,descendA,point] using congrArg Prod.snd hR3,
        congrArg Prod.snd hR4⟩
    have hzero := (lemma6_any_bridges tr.geom brL brB brR c.f.V).2 hz
    have hpos := zero_positions c.f.V (tr.geom.pointsWith brL brB brR) 16 hzero
    have hp0 : (tr.geom.Pt 0).1 = c.f.P := by
      simp [Trace.Pt,hstart,startKey,atPlace,time_start,pos]
      funext i; simp [scale]
    have hp (i : Nat) (hi : i ≤ 16) : (tr.geom.pointsWith brL brB brR i).1 = pos c.f i := by
      rw [hpos i hi]; change (tr.geom.Pt 0).1 + scale i c.f.V = pos c.f i
      rw [hp0,pos]
    have hdL := brL.zero_parent_initial (by decide) c.f (hzero 1 (by decide))
      (hzero 3 (by decide)) (hp 2 (by decide)) (hp 3 (by decide))
    have hdB := brB.zero_parent_initial (by decide) c.f (hzero 5 (by decide))
      (hzero 7 (by decide)) (hp 6 (by decide)) (hp 7 (by decide))
    have hdR := brR.zero_parent_initial (by decide) c.f (hzero 9 (by decide))
      (hzero 11 (by decide)) (hp 10 (by decide)) (hp 11 (by decide))
    have hcl := hC cL c hcL hc hdL.1 hdL.2.1
    have hcl' := hC cL' c hcL' hc hdL.2.2.1 hdL.2.2.2
    have hcb := hC cB c hcB hc hdB.1 hdB.2.1
    have hcb' := hC cB' c hcB' hc hdB.2.2.1 hdB.2.2.2
    have hcr := hC cR c hcR hc hdR.1 hdR.2.1
    have hcr' := hC cR' c hcR' hc hdR.2.2.1 hdR.2.2.2
    
    have hgL : tr.geom.run 2 = liftL gL (projL (tr.geom.run 2)) := by rw [hL2]; rfl
    have hgR : tr.geom.run (length A+length B+8) =
        liftR gR (projR (tr.geom.run (length A+length B+8))) := by rw [hR2]; rfl
    have hgl := tr.left_group gL hgL (length A) le_rfl
    rw [Nat.add_comm 2, hL3] at hgl
    have hgl' := liftL_group hgl
    have hgr := tr.right_group gR hgR (length A) le_rfl
    have hri : length A+length B+8+length A = 2*length A+length B+8 := by omega
    rw [hri,hR3] at hgr
    have hgr' := liftR_group hgr
    have hkeepL := (tr.rawSteps (length A+3) (by simp [length]; omega)).classify.keepL gL' gB
      (by rw [hL4]; rfl) (by rw [hB1]; rfl)
    have hkeepR := (tr.rawSteps (length A+length B+6) (by simp [length]; omega)).classify.keepR gB' gR
      (by rw [hB4]; rfl) (by rw [hR1]; rfl)
    
    have heL := brL.matching_zero hh (congrArg Copy.f (hcl.trans hcl'.symm)) rfl
      (S.constant _ kL' kL) (fun W => by
        have h := (lemma6 tr.geom.left W).1
        simpa [Trace.Pt,Trace.left,projL,Nat.add_comm 2] using h)
    have heR := brR.matching_zero hh (congrArg Copy.f (hcr.trans hcr'.symm)) rfl
      (S.constant _ kR' kR) (fun W => by
        have h := (lemma6 tr.geom.right W).1
        simpa [Trace.Pt,Trace.right,projR,hri] using h)
    let ltr := tr.leftOf gL hgL
    let rtr := tr.rightOf gR hgR
    have hLstart : ltr.geom.run 0 = startKey A (cL.childA hh S 2 gL kL).f := by
      change projL (tr.geom.run 2) = _
      rw [hL2]; rfl
    have hRstart : rtr.geom.run 0 = startKey A (cR.childA hh S 10 gR kR).f := by
      change projR (tr.geom.run (length A+length B+8)) = _
      rw [hR2]; rfl
    have hLzero : E 16 (cL.childA hh S 2 gL kL).f.V (ltr.geom.Pt 0)
        (ltr.geom.Pt (length A)) = 0 := by
      simpa [ltr,MixedTrace.leftOf,Trace.Pt,Trace.left,projL,Nat.add_comm 2,Copy.childA,
        descendA,child,brL] using heL.1
    have hRzero : E 16 (cR.childA hh S 10 gR kR).f.V (rtr.geom.Pt 0)
        (rtr.geom.Pt (length A)) = 0 := by
      simpa [rtr,MixedTrace.rightOf,Trace.Pt,Trace.right,projR,hri,Copy.childA,
        descendA,child,brR] using heR.1
    have hLsuccess := ia (copiesA hh S 2 gL C) (coherentA hh S 2 gL hC)
      (goodCopiesA hh S 2 gL hGood) (cL.childA hh S 2 gL kL) ⟨cL,hcL,kL,rfl⟩
      ltr hLstart hLzero
    have hRsuccess := ia (copiesA hh S 10 gR C) (coherentA hh S 10 gR hC)
      (goodCopiesA hh S 10 gR hGood) (cR.childA hh S 10 gR kR) ⟨cR,hcR,kR,rfl⟩
      rtr hRstart hRzero
    have hLsucc : Success A (c.a.1 (gL,kL)) (c.b.1 (gL,kL)) := by
      change Success A (cL.a.1 (gL,kL)) (cL.b.1 (gL,kL)) at hLsuccess
      rwa [hcl] at hLsuccess
    have hRsucc : Success A (c.a.1 (gR,kR)) (c.b.1 (gR,kR)) := by
      change Success A (cR.a.1 (gR,kR)) (cR.b.1 (gR,kR)) at hRsuccess
      rwa [hcr] at hRsuccess
    obtain ⟨g0,hg0⟩ := (hGood c hc).2.2
    have hgg := ((hg0 gL).mp ⟨kL,hLsucc⟩).trans (((hg0 gR).mp ⟨kR,hRsucc⟩).symm)
    have hdir : gB = gB' := hkeepL.symm.trans (hgl'.trans (hgg.trans hkeepR.symm))
    have hfibre : ip (vec gB') (vec (S.pick gB' kB')) = ip (vec gB') (vec (S.pick gB kB)) := by
      rw [hdir]
      exact S.constant _ _ _
    have heB := brB.matching_zero hh (congrArg Copy.f (hcb.trans hcb'.symm)) hdir
      hfibre (fun W => by
        have h := (lemma6 tr.geom.middle W).1
        simpa [Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
    let btr := tr.middleOf
    have hBstart : btr.geom.run 0 = startKey B (cB.childB S gB kB).f := by
      change projB (tr.geom.run (length A+5)) = _
      rw [hB2]; rfl
    have hBzero : E 16 (cB.childB S gB kB).f.V (btr.geom.Pt 0)
        (btr.geom.Pt (length B)) = 0 := by
      simpa [btr,MixedTrace.middleOf,Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
        Copy.childB,descendB,child,brB] using heB.1
    have hBsuccess := ib (copiesB S C) (coherentB hh S hC) (goodCopiesB S hGood)
      (cB.childB S gB kB) ⟨cB,hcB,gB,kB,rfl⟩ btr hBstart hBzero
    have hBsucc : Success B (c.a.2 (gB,kB)) (c.b.2 (gB,kB)) := by
      change Success B (cB.a.2 (gB,kB)) (cB.b.2 (gB,kB)) at hBsuccess
      rwa [hcb] at hBsuccess
    have hgb : gB = gL := hkeepL.symm.trans hgl'
    rw [hgb] at hBsucc
    exact ⟨gL,kL,kB,hLsucc,hBsucc⟩

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical BigOperators
variable {H t : Nat} (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)

def rootCopy (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) : Copy H t s :=
  ⟨root 128,a,b⟩

theorem coherent_singleton (c : Copy H t s) : Coherent ({c} : Set (Copy H t s)) := by
  intro u v hu hv _ _
  exact (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm

theorem good_singleton (c : Copy H t s) (h : Admissible s c.a c.b) :
    GoodCopies ({c} : Set (Copy H t s)) := by
  intro u hu
  have he := Set.mem_singleton_iff.mp hu
  rwa [he]

theorem decode_mixed (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (i j : Fin W)
    (h : graph hh S s W hW a b i j = true) :
    MixedStep hh S {rootCopy s a b} (decodeVertex hh S s W hW i).val
      (decodeVertex hh S s W hW j).val := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := of_decide_eq_true h
  rw [decode_on,decode_on]
  rcases hx with (⟨u,v,he,rfl,rfl⟩|⟨u,v,he,rfl,rfl⟩)|⟨u,v,he,rfl,rfl⟩
  · exact ⟨rootCopy s a b,Set.mem_singleton _,u,v,Or.inl he,rfl,rfl⟩
  · exact ⟨rootCopy s a b,Set.mem_singleton _,u,v,Or.inr (Or.inl he),rfl,rfl⟩
  · exact ⟨rootCopy s a b,Set.mem_singleton _,u,v,Or.inr (Or.inr he),rfl,rfl⟩

theorem walk_to_mixed (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (vs : List (Fin W))
    (h : walk (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) vs) :
    ∃ tr : MixedTrace hh S ({rootCopy s a b} : Set (Copy H t s)),
      tr.geom.run = listRun hh S s W hW vs ∧
      tr.geom.run 0 = startKey s (root 128) ∧ tr.geom.run (length s) = finishKey s (root 128) := by
  obtain ⟨tr,hr,h0,h1⟩ := walk_to_trace hh S s W hW a b vs h
  obtain ⟨hend,hchain⟩ := h
  let l := source hh S s W hW :: vs
  have hstep : ∀ i < vs.length, MixedStep hh S ({rootCopy s a b} : Set (Copy H t s))
      (listRun hh S s W hW vs i) (listRun hh S s W hW vs (i+1)) := by
    intro i hi
    have hi' : i+1 < l.length := by simp [l]; omega
    have he := List.isChain_iff_getElem.mp hchain i hi'
    apply decode_mixed hh S s W hW a b
    change graph hh S s W hW a b (l[i]?.getD (source hh S s W hW))
      (l[i+1]?.getD (source hh S s W hW)) = true
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hi']
    exact he
  have hlast : listRun hh S s W hW vs vs.length = finishKey s (root 128) := by
    rw [List.getLast?_eq_getElem?] at hend
    simp only [List.length_cons,Nat.add_sub_cancel] at hend
    simp only [listRun,hend,Option.getD_some,sink,decode_on]
    exact key_finish hh S s _
  have h0' : layer s (listRun hh S s W hW vs 0).1 = 0 := by
    rw [← hr,h0]; exact layer_start _
  have hn : layer s (listRun hh S s W hW vs vs.length).1 = length s := by
    rw [hlast]; exact layer_finish _
  have hlen : vs.length = length s := (run_layers _ _ h0' (fun i hi => (hstep i hi).geometry) _ le_rfl).symm.trans hn
  let mtr : MixedTrace hh S ({rootCopy s a b} : Set (Copy H t s)) :=
    ⟨tr,fun i hi => by rw [hr]; exact hstep i (by omega)⟩
  exact ⟨mtr,hr,h0,h1⟩

theorem lemma7_reverse (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (hGood : Admissible s a b) (h : reachable (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW)) :
    Success s a b := by
  obtain ⟨vs,hvs⟩ := h
  obtain ⟨tr,_,h0,h1⟩ := walk_to_mixed hh S s W hW a b vs hvs
  have he : E 16 (rootCopy s a b).f.V (tr.geom.Pt 0) (tr.geom.Pt (length s)) = 0 := by
    simp [rootCopy,Trace.Pt,h0,h1,startKey,finishKey,atPlace,root,pos,Geo.clock,E,energy,Geo.sq]
  exact lemma7_mixed s _ (coherent_singleton s _) (good_singleton s _ hGood) _ (Set.mem_singleton _) tr h0 he

theorem lemma7 (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (hGood : Admissible s a b) :
    reachable (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) ↔ Success s a b :=
  ⟨lemma7_reverse hh S s W hW a b hGood,lemma7_forward hh S s W hW a b⟩

variable (T : InputTree) (hfit : Fits H T.shape W)

theorem input_graph_correct (ht : 0 < t) (z : Bool) (θ : Mark (Dir H) t T)
    (a : Raw (Dir H) t true T.shape) (b : Raw (Dir H) t false T.shape)
    (h : 0 < (inputFamily (G := Dir H) (by change 0 < Fintype.card (Digit 128 H); rw [digit_card]; exact pow_pos hh _) ht T).raw z θ (a,b)) :
    reachable (graph hh S T.shape W hfit a b) (source hh S T.shape W hfit) (sink hh S T.shape W hfit) ↔ z = true := by
  have hs := input_support (G := Dir H) (by change 0 < Fintype.card (Digit 128 H); rw [digit_card]; exact pow_pos hh _) ht T z θ a b h
  exact (lemma7 hh S T.shape W hfit a b hs.1).trans hs.2

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical BigOperators
variable {Θ I J : Type} [Fintype Θ] [Fintype I] [Fintype J]

def fullLaw (D : InputFamily Θ I J) (z : Bool) (x : Θ × I × J) : ℝ :=
  D.latent x.1 * D.raw z x.1 x.2

theorem fullLaw_law (D : InputFamily Θ I J) (z : Bool) : IsLaw (fullLaw D z) := by
  constructor
  · intro x
    exact mul_nonneg (D.latent_law.nonneg _) ((D.raw_law _ _).nonneg _)
  · unfold fullLaw
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,(D.raw_law _ _).mass,mul_one,D.latent_law.mass]

theorem support_sum {X : Type} [Fintype X] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (f : X → ℝ) : (∑ x : {x // 0 < μ x}, μ x.val*f x.val) = ∑ x, μ x*f x := by
  rw [← Finset.sum_subtype (p := fun x => 0 < μ x) (Finset.univ.filter (fun x => 0 < μ x))
    (by simp) (fun x => μ x*f x),Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < μ x
  · simp [hx]
  · have hz : μ x = 0 := le_antisymm (le_of_not_gt hx) (hμ x)
    simp [hz]

variable {H t : Nat} (hh : 0 < H) (S : Fibres 128 H t) (T : InputTree) (W : Nat)
    (hfit : Fits H T.shape W) (ht : 0 < t)

theorem dirCardPos (hh : 0 < H) : 0 < Fintype.card (Dir H) := by
  change 0 < Fintype.card (Digit 128 H)
  rw [digit_card]; exact pow_pos hh _

def D : InputFamily (Mark (Dir H) t T) (Raw (Dir H) t true T.shape) (Raw (Dir H) t false T.shape) :=
  inputFamily (dirCardPos hh) ht T

abbrev FullInput (H t : Nat) (T : InputTree) :=
  Mark (Dir H) t T × Raw (Dir H) t true T.shape × Raw (Dir H) t false T.shape

abbrev Support (hh : 0 < H) (ht : 0 < t) (T : InputTree) (z : Bool) :=
  {x : FullInput H t T // 0 < fullLaw (D hh T ht) z x}

def graphSamples (z : Bool) :
    Samples (source hh S T.shape W hfit) (sink hh S T.shape W hfit) z where
  X := Support hh ht T z
  μ x := fullLaw (D hh T ht) z x.val
  nonneg x := x.property.le
  mass := by
    have h := support_sum (fullLaw (D hh T ht) z) (fullLaw_law (D hh T ht) z).nonneg (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans (fullLaw_law _ _).mass
  left x := aliceEdges hh S T.shape W hfit x.val.2.1
  right x := bobEdges hh S T.shape W hfit x.val.2.2
  graph x := graph hh S T.shape W hfit x.val.2.1 x.val.2.2
  simple _ := graph_simple hh S T.shape W hfit _ _
  order _ := local_order hh S T.shape W hfit _ _
  correct x := by
    have h := x.property
    have hθ := (D hh T ht).latent_law.nonneg x.val.1
    have hr : 0 < (D hh T ht).raw z x.val.1 x.val.2 := by
      rcases mul_pos_iff.mp h with h|h
      · exact h.2
      · linarith [h.1]
    exact input_graph_correct hh S W T hfit ht z x.val.1 x.val.2.1 x.val.2.2 hr

def H0 : Nat := 2^256
theorem H0_pos : 0 < H0 := pow_pos (by decide) _

theorem d0 : d H0 = 2^32768 := by
  unfold d H0
  rw [← pow_mul]

theorem r0 : rn H0 = 2^272 := by
  unfold rn H0
  change 2^16 * 2^256 = 2^272
  rw [← pow_add]

theorem q0 : qn H0 = 2^276 := by
  unfold qn
  rw [r0]
  change 2^4 * 2^272 = 2^276
  rw [← pow_add]

theorem F0 : F H0 = 2^35876 := by
  unfold F
  rw [q0,r0,← pow_mul,← pow_add,← pow_add]

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo

def aLoss : Nat := 6+32768+35876
def bLoss : Nat := 6+35876

theorem pow_two_mul (i j : Nat) : (2:Nat)^i * 2^j = 2^(i+j) :=
  (pow_add 2 i j).symm

theorem pow_two_double (i : Nat) : (2:Nat)^i + 2^i = 2^(i+1) := by
  rw [pow_succ,Nat.mul_two]

theorem mul_powers3 (m x y i j l : Nat)
    (hm : m = 2^i) (hx : x = 2^j) (hy : y = 2^l) :
    m*x*y = 2^(i+j+l) := by
  rw [hm,hx,hy,← pow_add,← pow_add]

theorem mul_powers2 (m x i j : Nat) (hm : m = 2^i) (hx : x = 2^j) :
    m*x = 2^(i+j) := by rw [hm,hx,← pow_add]

theorem denom_left : 64*d H0*F H0 = 2^aLoss :=
  mul_powers3 64 (d H0) (F H0) 6 32768 35876 (by decide) d0 F0

theorem denom_right : 64*F H0 = 2^bLoss :=
  mul_powers2 64 (F H0) 6 35876 (by decide) F0

theorem parent_min : 32*d H0 = 2^(5+32768) :=
  mul_powers2 32 (d H0) 5 32768 (by decide) d0

def candidates0 : Nat := candidateCount H0_pos 128

theorem candidates_pos : 0 < candidates0 := count_pos H0_pos

theorem fibre_slots : 128*H0^2+1 ≤ 2^520 := by
  have he : 128*H0^2 = 2^519 := by
    change 2^7*(2^256)^2 = 2^519
    rw [← pow_mul,← pow_add]
  have h1 : 1 ≤ (2:Nat)^519 := Nat.one_le_pow 519 2 (by decide)
  calc
    128*H0^2+1 = 2^519+1 := congrArg (· + 1) he
    _ ≤ 2^519+2^519 := Nat.add_le_add_left h1 _
    _ = 2^520 := pow_two_double 519

theorem mul_cancel_bound {a b t p : Nat} (h : a ≤ b*t) (hb : b ≤ p)
    {c : Nat} (he : p*c = a) (hp : 0 < p) : c ≤ t := by
  have hh := h.trans (Nat.mul_le_mul_right t hb)
  rw [← he] at hh
  exact Nat.le_of_mul_le_mul_left hh hp

theorem candidates_bound : 2^32248 ≤ candidates0 := by
  have h := count_bound (p := 128) H0_pos
  have hd : H0^128 = (2:Nat)^32768 := d0
  have he := (pow_two_mul 520 32248).trans hd.symm
  exact mul_cancel_bound h fibre_slots he (Nat.pow_pos (by decide : 0 < (2:Nat)))

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section

def shortWidth (k : Nat) : Nat := 8*k^2+64

structure Node where
  clock : Schedule.State
  exp : Nat
  q : Nat
  u : Nat

def Node.W (s : Node) : Nat := 2^s.exp

def Node.left (s : Node) : Node :=
  ⟨Schedule.left s.clock,s.exp-aLoss,s.q+1,s.u⟩

def Node.right (k : Nat) (s : Node) : Node :=
  ⟨Schedule.right s.clock,s.exp-bLoss,s.q+1,s.u+shortWidth k⟩

def Node.root (k : Nat) : Node :=
  ⟨Schedule.root k,393216*k,0,0⟩

def Node.base (s : Node) : Nat := s.W/8-1

structure GoodNode (k : Nat) (s : Node) : Prop where
  valid : Schedule.Valid s.clock
  rounds : s.clock.r ≤ 2^k
  counts : ∀ i, s.clock.D i ≤ s.q
  shrink : Schedule.Z s.clock < Schedule.limit k s.q
  depth : s.q ≤ 4*k
  exponent : 65536*k + aLoss*(4*k-s.q) ≤ s.exp
  width : s.u ≤ s.q*shortWidth k

theorem root_good (k : Nat) : GoodNode k (Node.root k) := by
  refine ⟨Schedule.root_valid k,le_rfl,?_,Schedule.root_limit k,?_,?_,?_⟩
  · intro i; exact le_refl 0
  · change 0 ≤ 4*k; omega
  · change 65536*k+aLoss*(4*k-0) ≤ 393216*k
    unfold aLoss
    omega
  · change 0 ≤ 0*shortWidth k; omega

theorem GoodNode.live_depth {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : s.q < 4*k := by
  by_contra! h
  have he : s.q = 4*k := le_antisymm g.depth h
  have hz := g.shrink
  rw [he] at hz
  have hs := Schedule.lemma9_stop g.valid hz
  rcases hs with hs|hs
  · exact (Nat.ne_of_gt hl.1) hs
  · exact (not_lt_of_ge hs) hl.2

theorem GoodNode.left_loss {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : aLoss ≤ s.exp := by
  have hq := g.live_depth hl
  have he := g.exponent
  have hm : 1 ≤ 4*k-s.q := by omega
  exact (by simpa using Nat.mul_le_mul_left aLoss hm : aLoss ≤ aLoss*(4*k-s.q)).trans (by omega)

theorem GoodNode.right_loss {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : bLoss ≤ s.exp :=
  (by decide : bLoss ≤ aLoss).trans (g.left_loss hl)

theorem GoodNode.left_good {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : GoodNode k s.left := by
  have hq := g.live_depth hl
  have he := g.exponent
  refine ⟨Schedule.left_valid g.valid hl,?_,?_,(Schedule.branch_limits hl g.shrink).1,?_,?_,?_⟩
  · change Schedule.cut s.clock ≤ 2^k
    exact (Schedule.cut_le s.clock).trans ((Nat.sub_le _ _).trans g.rounds)
  · intro i
    change s.clock.D i ≤ s.q+1
    exact (g.counts i).trans (Nat.le_succ _)
  · change s.q+1 ≤ 4*k
    omega
  · change 65536*k+aLoss*(4*k-(s.q+1)) ≤ s.exp-aLoss
    unfold aLoss at *
    omega
  · change s.u ≤ (s.q+1)*shortWidth k
    exact g.width.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem GoodNode.right_good {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : GoodNode k (s.right k) := by
  have hq := g.live_depth hl
  have he := g.exponent
  refine ⟨Schedule.right_valid g.valid,g.rounds,?_,(Schedule.branch_limits hl g.shrink).2,?_,?_,?_⟩
  · intro i
    change Schedule.advance s.clock.D (Schedule.cut s.clock) i ≤ s.q+1
    unfold Schedule.advance
    have hi := g.counts i
    split <;> omega
  · change s.q+1 ≤ 4*k
    omega
  · change 65536*k+aLoss*(4*k-(s.q+1)) ≤ s.exp-bLoss
    unfold aLoss bLoss at *
    omega
  · change s.u+shortWidth k ≤ (s.q+1)*shortWidth k
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right g.width _

theorem GoodNode.W_lower {k : Nat} {s : Node} (g : GoodNode k s) :
    2^(65536*k) ≤ s.W :=
  Nat.pow_le_pow_right (by decide) (by have := g.exponent; omega)

theorem GoodNode.W_parent {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    32*d H0 ≤ s.W :=
  parent_min.le.trans ( (Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
    (show 5+32768 ≤ 65536*k from by omega)).trans g.W_lower)

theorem GoodNode.W_26 {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    26 ≤ s.W := by
  have h : (2:Nat)^5 ≤ 2^(65536*k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : 26 ≤ (2:Nat)^5).trans (h.trans g.W_lower)

theorem GoodNode.base_eq {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    s.base+1 = s.W/8 := by
  have hw := g.W_26 hk
  unfold Node.base
  omega

theorem GoodNode.base_ge {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    2 ≤ s.base := by
  have hw := g.W_26 hk
  unfold Node.base
  omega

theorem GoodNode.left_budget {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    s.left.W = s.W/(64*d H0*F H0) := by
  rw [denom_left]
  exact (Nat.pow_div (g.left_loss hl) (by decide : 0 < (2:Nat))).symm

theorem GoodNode.right_budget {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    (s.right k).W = s.W/(64*F H0) := by
  rw [denom_right]
  exact (Nat.pow_div (g.right_loss hl) (by decide : 0 < (2:Nat))).symm

theorem GoodNode.left_exact {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    s.left.W*(64*d H0*F H0) = s.W := by
  rw [denom_left]
  exact Nat.pow_sub_mul_pow 2 (g.left_loss hl)

theorem GoodNode.right_exact {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    (s.right k).W*(64*F H0) = s.W := by
  rw [denom_right]
  exact Nat.pow_sub_mul_pow 2 (g.right_loss hl)

inductive Plan (k : Nat) : Node → Type where
  | leaf {s : Node} (g : GoodNode k s) (h : Schedule.stopped k s.clock) : Plan k s
  | fork {s : Node} (g : GoodNode k s) (h : Schedule.live k s.clock)
      (A : Plan k s.left) (B : Plan k (s.right k)) : Plan k s

def buildPlan (k fuel : Nat) (s : Node) (g : GoodNode k s)
    (hq : s.q+fuel = 4*k) : Plan k s := by
  classical
  induction fuel generalizing s with
  | zero =>
    have hz := g.shrink
    have he : s.q = 4*k := by omega
    rw [he] at hz
    exact .leaf g (Schedule.lemma9_stop g.valid hz)
  | succ fuel ih =>
    by_cases hs : Schedule.stopped k s.clock
    · exact .leaf g hs
    · have hl := Schedule.not_stopped_live g.valid hs
      exact .fork g hl (ih s.left (g.left_good hl) (by change s.q+1+fuel = 4*k; omega))
        (ih (s.right k) (g.right_good hl) (by change s.q+1+fuel = 4*k; omega))

def rootPlan (k : Nat) : Plan k (Node.root k) :=
  buildPlan k (4*k) (Node.root k) (root_good k) (by simp [Node.root])

def Plan.inputTree {k : Nat} {s : Node} : Plan k s → InputTree
  | .leaf _ _ => .leaf s.base
  | .fork _ _ A B => .fork A.inputTree B.inputTree

def Plan.height {k : Nat} {s : Node} : Plan k s → Nat
  | .leaf _ _ => 0
  | .fork _ _ A B => max A.height B.height + 1

theorem Plan.depth_bound {k : Nat} {s : Node} (p : Plan k s) :
    s.q+p.height ≤ 4*k := by
  induction p with
  | leaf g _ => exact g.depth
  | @fork s g hl A B ihA ihB =>
    change s.left.q+A.height ≤ 4*k at ihA
    change (s.right k).q+B.height ≤ 4*k at ihB
    change s.q+1+A.height ≤ 4*k at ihA
    change s.q+1+B.height ≤ 4*k at ihB
    change s.q+(max A.height B.height+1) ≤ 4*k
    omega

theorem Plan.fits {k : Nat} {s : Node} (hk : 1 ≤ k) (p : Plan k s) :
    Fits H0 p.inputTree.shape s.W := by
  induction p with
  | @leaf s g hs =>
    change Fits H0 (.leaf (s.base+1)) s.W
    rw [g.base_eq hk]
    exact fits_leaf_budget H0 s.W (g.W_26 hk)
  | @fork s g hl A B ihA ihB =>
    change 32*d H0 ≤ s.W ∧ Fits H0 A.inputTree.shape (s.W/(64*d H0*F H0)) ∧
      Fits H0 B.inputTree.shape (s.W/(64*F H0))
    rw [← g.left_budget hl,← g.right_budget hl]
    exact ⟨g.W_parent hk,ihA,ihB⟩

def rootTree (k : Nat) : InputTree := (rootPlan k).inputTree

theorem root_height (k : Nat) : (rootPlan k).height ≤ 4*k :=
  by simpa only [Node.root,Nat.zero_add] using (rootPlan k).depth_bound

theorem root_fits (k : Nat) (hk : 1 ≤ k) :
    Fits H0 (rootTree k).shape (2^(393216*k)) :=
  (rootPlan k).fits hk

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo

def InputTree.height : InputTree → Nat
  | .leaf _ => 0
  | .fork A B => max A.height B.height+1

theorem Plan.input_height {k : Nat} {s : Node} (p : Plan k s) :
    p.inputTree.height = p.height := by
  induction p with
  | leaf _ _ => rfl
  | fork _ _ A B ihA ihB =>
    change max A.inputTree.height B.inputTree.height+1 = max A.height B.height+1
    rw [ihA,ihB]

theorem root_tree_height (k : Nat) : (rootTree k).height ≤ 4*k := by
  unfold rootTree
  rw [Plan.input_height]
  exact root_height k

def nRoot (k : Nat) : Nat := 2^(393216*k)

def rootFibres : Fibres 128 H0 candidates0 := makeFibres H0_pos 128

def rootSource (k : Nat) (hk : 1 ≤ k) : Fin (nRoot k) :=
  source H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)

def rootSink (k : Nat) (hk : 1 ≤ k) : Fin (nRoot k) :=
  sink H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)

def rootSamples (k : Nat) (hk : 1 ≤ k) (z : Bool) :
    Samples (rootSource k hk) (rootSink k hk) z :=
  graphSamples H0_pos rootFibres (rootTree k) _ (root_fits k hk) candidates_pos z

end
end Reach285.RecGraph
end

section

namespace Reach250.Shared
open Reach285 Reach285.RecGraph AtlasA
noncomputable section

theorem length_le_height (T : InputTree) :
    RecGraph.length T.shape ≤ 16*4^T.height := by
  induction T with
  | leaf d => simp [InputTree.shape,RecGraph.length,InputTree.height]
  | fork A B ha hb =>
    have hA := Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (le_max_left A.height B.height))
    have hB := Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (le_max_right A.height B.height))
    have hp : 0 < (4:Nat)^max A.height B.height := Nat.pow_pos (by decide)
    simp only [InputTree.shape,RecGraph.length,InputTree.height,pow_succ]
    omega

theorem root_length_lt (k : Nat) (hk : 1 ≤ k) :
    RecGraph.length (rootTree k).shape < nRoot k := by
  calc
    _ ≤ 16*4^(rootTree k).height := length_le_height _
    _ ≤ 16*4^(4*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (root_tree_height k))
    _ = 2^(4+8*k) := by
      rw [show (4:Nat) = 2^2 by decide, ← pow_mul, show (16:Nat) = 2^4 by decide, ← pow_add]
      congr 1 <;> omega
    _ < nRoot k := by
      unfold nRoot
      exact Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (by omega)

def rootLayer (k : Nat) (hk : 1 ≤ k) (i : Fin (nRoot k)) : Fin (nRoot k) :=
  ⟨layer (rootTree k).shape
      (decodeVertex H0_pos rootFibres (rootTree k).shape (nRoot k) (root_fits k hk) i).val.1,
    (layer_le _ _).trans_lt (root_length_lt k hk)⟩

theorem rootLayer_source (k : Nat) (hk : 1 ≤ k) :
    (rootLayer k hk (rootSource k hk)).val = 0 := by
  have h := decode_on H0_pos rootFibres (rootTree k).shape (nRoot k) (root_fits k hk)
    (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (start (rootTree k).shape))
  calc
    _ = layer (rootTree k).shape
        (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (start (rootTree k).shape)).val.1 :=
      congrArg (fun x => layer (rootTree k).shape x.val.1) h
    _ = 0 := by
      change layer _ (place _ (start _)) = 0
      rw [place_start]
      exact layer_start _

theorem rootLayer_sink (k : Nat) (hk : 1 ≤ k) :
    (rootLayer k hk (rootSink k hk)).val = RecGraph.length (rootTree k).shape := by
  have h := decode_on H0_pos rootFibres (rootTree k).shape (nRoot k) (root_fits k hk)
    (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (finish (rootTree k).shape))
  calc
    _ = layer (rootTree k).shape
        (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (finish (rootTree k).shape)).val.1 :=
      congrArg (fun x => layer (rootTree k).shape x.val.1) h
    _ = _ := by
      change layer _ (place _ (finish _)) = _
      rw [place_finish]
      exact layer_finish _

abbrev AliceRaw (k : Nat) := Raw (Dir H0) candidates0 true (rootTree k).shape
abbrev BobRaw (k : Nat) := Raw (Dir H0) candidates0 false (rootTree k).shape

def rootGraph (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) (b : BobRaw k) : Graph (nRoot k) :=
  graph H0_pos rootFibres (rootTree k).shape _ (root_fits k hk) a b

def rootLeft (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) : Graph (nRoot k) :=
  graphOf H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)
    (leftArc H0_pos rootFibres (rootTree k).shape (Geo.root 128) a)

def rootRight (k : Nat) (hk : 1 ≤ k) (b : BobRaw k) : Graph (nRoot k) :=
  graphOf H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)
    (rightArc H0_pos rootFibres (rootTree k).shape (Geo.root 128) b)

theorem rootGraph_union (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) (b : BobRaw k)
    (i j : Fin (nRoot k)) :
    rootGraph k hk a b i j = true ↔ rootLeft k hk a i j = true ∨ rootRight k hk b i j = true := by
  simp only [rootGraph,rootLeft,rootRight,graph,graphOf,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    rcases h with h|h
    · exact Or.inl ⟨x,y,h,hx,hy⟩
    · exact Or.inr ⟨x,y,h,hx,hy⟩
  · rintro (⟨x,y,h,hx,hy⟩|⟨x,y,h,hx,hy⟩)
    · exact ⟨x,y,Or.inl h,hx,hy⟩
    · exact ⟨x,y,Or.inr h,hx,hy⟩

theorem rootGraph_layer (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) (b : BobRaw k)
    (i j : Fin (nRoot k)) (he : rootGraph k hk a b i j = true) :
    (rootLayer k hk j).val = (rootLayer k hk i).val+1 := by
  exact (decode_step H0_pos rootFibres (rootTree k).shape _ (root_fits k hk) a b i j he).layer_step

theorem rootGraph_correct (k : Nat) (hk : 1 ≤ k) (z : Bool)
    (x : Support H0_pos candidates_pos (rootTree k) z) :
    reachable (rootGraph k hk x.val.2.1 x.val.2.2) (rootSource k hk) (rootSink k hk) ↔ z = true :=
  (rootSamples k hk z).correct x

end
end Reach250.Shared
end

section

namespace Reach250
open AtlasA

variable {n : Nat} {g : Graph n} {w : Fin n → Fin n → Nat}
    {φ : Fin n → Nat} {s t : Fin n} {p : List (Fin n)}

def walkCost (w : Fin n → Fin n → Nat) (s : Fin n) (p : List (Fin n)) : Nat :=
  (((s :: p).zip p).map fun (a,b) => w a b).sum

theorem walkCost_cons (u : Fin n) :
    walkCost w s (u :: p) = w s u + walkCost w u p := by
  simp [walkCost]

theorem walk_potential (hp : walk g s t p)
    (hφ : ∀ a b, g a b = true → φ b ≤ φ a + w a b) :
    φ t ≤ φ s + walkCost w s p ∧
    (φ t = φ s + walkCost w s p ↔
      (s :: p).IsChain (fun a b => φ b = φ a + w a b)) := by
  induction p generalizing s with
  | nil =>
    have he : s = t := by simpa using hp.1
    subst t
    exact ⟨Nat.le_refl _, ⟨fun _ => .singleton _, fun _ => rfl⟩⟩
  | cons u p ih =>
    obtain ⟨hstep, hchain⟩ := List.isChain_cons_cons.mp hp.2
    have hu : walk g u t p := ⟨by simpa only [List.getLast?_cons_cons] using hp.1, hchain⟩
    obtain ⟨hle, hiff⟩ := ih hu
    have hfirst := hφ s u hstep
    rw [walkCost_cons, List.isChain_cons_cons, ← hiff]
    omega

theorem weightedDist_attained (hg : connected g) (w : Fin n → Fin n → Nat)
    (s t : Fin n) :
    ∃ p, walk g s t p ∧ weightedDist g w s t = walkCost w s p := by
  obtain ⟨p, hp⟩ := hg s t
  let costs := {k : Nat | ∃ q, walk g s t q ∧ k = walkCost w s q}
  have ne : costs.Nonempty := ⟨walkCost w s p, p, hp, rfl⟩
  exact Nat.sInf_mem ne

theorem weightedDist_le_cost (hp : walk g s t p) (w : Fin n → Fin n → Nat) :
    weightedDist g w s t ≤ walkCost w s p := by
  unfold weightedDist
  exact Nat.sInf_le ⟨p, hp, rfl⟩

theorem weightedDist_potential (hg : connected g) (s t : Fin n)
    (hφ : ∀ a b, g a b = true → φ b ≤ φ a + w a b) :
    φ t ≤ φ s + weightedDist g w s t := by
  obtain ⟨p, hp, he⟩ := weightedDist_attained hg w s t
  rw [he]
  exact (walk_potential hp hφ).1

theorem weightedDist_eq_iff_tight (hg : connected g) (hs : φ s = 0)
    (hφ : ∀ a b, g a b = true → φ b ≤ φ a + w a b) :
    weightedDist g w s t = φ t ↔
      ∃ p, walk g s t p ∧ (s :: p).IsChain (fun a b => φ b = φ a + w a b) := by
  constructor
  · intro hd
    obtain ⟨p, hp, he⟩ := weightedDist_attained hg w s t
    exact ⟨p, hp, (walk_potential hp hφ).2.mp (by omega)⟩
  · rintro ⟨p, hp, ht⟩
    have he := (walk_potential hp hφ).2.mpr ht
    have hl := weightedDist_potential hg s t hφ
    have hu := weightedDist_le_cost hp w
    omega

end Reach250
end

section

namespace Reach250
open AtlasA

variable {m n : Nat} {g : Graph n} {w : Fin n → Fin n → Nat} {φ : Fin n → Nat}
    {a b c : Fin n} {G : Graph m}

def Tight (g : Graph n) (w : Fin n → Fin n → Nat) (φ : Fin n → Nat)
    (a b : Fin n) : Prop :=
  ∃ p, walk g a b p ∧ (a :: p).IsChain (fun x y => φ y = φ x + w x y)

theorem tight_refl (a : Fin n) : Tight g w φ a a :=
  ⟨[], ⟨rfl, .singleton _⟩, .singleton _⟩

theorem tight_prepend (hab : g a b = true) (he : φ b = φ a + w a b)
    (t : Tight g w φ b c) : Tight g w φ a c := by
  obtain ⟨p, ⟨hend, hp⟩, hφ⟩ := t
  exact ⟨b :: p, ⟨by simpa only [List.getLast?_cons_cons] using hend,
    List.isChain_cons_cons.mpr ⟨hab, hp⟩⟩, List.isChain_cons_cons.mpr ⟨he, hφ⟩⟩

theorem tight_trans (ab : Tight g w φ a b) (bc : Tight g w φ b c) :
    Tight g w φ a c := by
  obtain ⟨p, hp, he⟩ := ab
  induction p generalizing a with
  | nil =>
    have h : a = b := by simpa using hp.1
    exact h.symm ▸ bc
  | cons u p ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hp.2
    obtain ⟨e1, e2⟩ := List.isChain_cons_cons.mp he
    exact tight_prepend h1 e1
      (ih ⟨by simpa only [List.getLast?_cons_cons] using hp.1, h2⟩ e2)

theorem project_tight (π : Fin n → Fin m)
    (step : ∀ x y, g x y = true → φ y = φ x + w x y → π x = π y ∨ G (π x) (π y) = true)
    (t : Tight g w φ a b) : reachable G (π a) (π b) := by
  obtain ⟨p, hp, he⟩ := t
  induction p generalizing a with
  | nil =>
    have h : a = b := by simpa using hp.1
    subst a
    exact ⟨[], rfl, .singleton _⟩
  | cons u p ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hp.2
    obtain ⟨e1, e2⟩ := List.isChain_cons_cons.mp he
    have suf := ih (a := u) ⟨by simpa only [List.getLast?_cons_cons] using hp.1, h2⟩ e2
    rcases step a u h1 e1 with same | arc
    · rw [same]
      exact suf
    · obtain ⟨q, hq⟩ := suf
      exact ⟨π u :: q, by simpa only [List.getLast?_cons_cons] using hq.1,
        List.isChain_cons_cons.mpr ⟨arc, hq.2⟩⟩

theorem lift_directed {s t : Fin m} (entry : Fin m → Bool → Fin n)
    (route : ∀ x y, G x y = true → ∀ side, ∃ side',
      Tight g w φ (entry x side) (entry y side'))
    (finish : ∀ side, Tight g w φ (entry t side) b) (hr : reachable G s t) :
    ∀ side, Tight g w φ (entry s side) b := by
  obtain ⟨p, hp⟩ := hr
  induction p generalizing s with
  | nil =>
    have h : s = t := by simpa using hp.1
    rw [h]
    exact finish
  | cons u p ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hp.2
    intro side
    obtain ⟨side', seg⟩ := route s u h1 side
    exact tight_trans seg (ih (s := u)
      ⟨by simpa only [List.getLast?_cons_cons] using hp.1, h2⟩ side')

theorem dist_iff_reachable {s t : Fin m} (π : Fin n → Fin m)
    (entry : Fin m → Bool → Fin n) (hg : connected g)
    (hs : φ (entry s false) = 0) (src : π (entry s false) = s) (dst : π b = t)
    (bound : ∀ x y, g x y = true → φ y ≤ φ x + w x y)
    (step : ∀ x y, g x y = true → φ y = φ x + w x y → π x = π y ∨ G (π x) (π y) = true)
    (route : ∀ x y, G x y = true → ∀ side, ∃ side',
      Tight g w φ (entry x side) (entry y side'))
    (finish : ∀ side, Tight g w φ (entry t side) b) :
    weightedDist g w (entry s false) b = φ b ↔ reachable G s t := by
  rw [weightedDist_eq_iff_tight hg hs bound]
  constructor
  · intro h
    have res := project_tight (a := entry s false) (b := b) π step h
    rwa [src, dst] at res
  · intro h
    exact lift_directed entry route finish h false

end Reach250
end

section

namespace Reach250.Gadget

abbrev Track (N H : Nat) := Fin N × Bool × Fin (H+1)

variable {N H : Nat}

def endCol (H : Nat) (side : Bool) : Fin (H+1) :=
  if side then Fin.last H else 0

def entry (v : Fin N) (side : Bool) : Track N H :=
  (v, side, endCol H side)

def exit (v : Fin N) (side : Bool) : Track N H :=
  (v, !side, endCol H side)

def phi (ell : Fin N → Fin N) (x : Track N H) : Nat :=
  (ell x.1).val * (H+1) + if x.2.1 then H-x.2.2.val else x.2.2.val

theorem phi_entry (ell : Fin N → Fin N) (v : Fin N) (side : Bool) :
    phi ell (entry (H := H) v side) = (ell v).val*(H+1) := by
  cases side <;> simp [phi, entry, endCol]

theorem phi_exit (ell : Fin N → Fin N) (v : Fin N) (side : Bool) :
    phi ell (exit (H := H) v side) = (ell v).val*(H+1)+H := by
  cases side <;> simp [phi, exit, endCol]

theorem phi_lt (ell : Fin N → Fin N) (x : Track N H) :
    phi ell x < N*(H+1) := by
  rcases x with ⟨v,a,j⟩
  have hv := Nat.mul_le_mul_right (H+1) (show (ell v).val+1 ≤ N from (ell v).isLt)
  rw [Nat.add_mul, one_mul] at hv
  have hj : j.val ≤ H := by omega
  cases a <;> simp [phi] <;> omega

theorem phi_lt_budget (ell : Fin N → Fin N) (x : Track N H)
    {n : Nat} (h : N*(H+1) ≤ n) : phi ell x < n :=
  (phi_lt ell x).trans_le h

theorem phi_step_false (ell : Fin N → Fin N) (v : Fin N) (j : Fin H) :
    phi ell (v,false,j.succ) = phi ell (v,false,j.castSucc) + 1 := by
  simp [phi]
  omega

theorem phi_step_true (ell : Fin N → Fin N) (v : Fin N) (j : Fin H) :
    phi ell (v,true,j.castSucc) = phi ell (v,true,j.succ) + 1 := by
  have hj := j.isLt
  simp [phi]
  omega

theorem phi_vertical (ell : Fin N → Fin N) (v : Fin N) (side : Bool) :
    phi ell (exit (H := H) v side) = phi ell (entry (H := H) v side)+H := by
  rw [phi_exit, phi_entry]

theorem phi_layer (ell : Fin N → Fin N) (u v : Fin N) (side : Bool)
    (h : (ell v).val = (ell u).val+1) :
    phi ell (entry (H := H) v side) = phi ell (exit (H := H) u side)+1 := by
  rw [phi_entry, phi_exit, h, Nat.add_mul, one_mul]
  omega

end Reach250.Gadget
end

section

namespace Reach250.Gadget

def size (L : Nat) : Nat := 16*L^2

def coreSize (N L r : Nat) : Nat := 2*N*(L*r+1)+(r+1)*L+4*L+1

abbrev Vertex (N L r : Nat) :=
  Track N (L*r) ⊕ ((Fin (r+1) × Fin L) ⊕ ((Bool × Fin (2*L)) ⊕
    (Unit ⊕ Fin (size L-coreSize N L r))))

variable {N L r : Nat}

def onTrack (x : Track N (L*r)) : Vertex N L r := .inl x
def spoke (i : Fin (r+1)) (d : Fin L) : Vertex N L r := .inr (.inl (i,d))
def branch (b : Bool) (d : Fin (2*L)) : Vertex N L r := .inr (.inr (.inl (b,d)))
def centre : Vertex N L r := .inr (.inr (.inr (.inl ())))
def leaf (i : Fin (size L-coreSize N L r)) : Vertex N L r :=
  .inr (.inr (.inr (.inr i)))

theorem coreSize_le {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hL : L = N*r) : coreSize N L r ≤ size L := by
  have hNL : N ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_right N hr
  have hrL : r ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left r hN
  have hp : 1 ≤ L := hN.trans hNL
  have hNH : N*(L*r) = L*L := by calc
    N*(L*r) = (N*r)*L := by ring
    _ = L*L := by rw [← hL]
  have hrmul := Nat.mul_le_mul_right L hrL
  have hLmul : L ≤ L*L := by simpa using Nat.mul_le_mul_right L hp
  unfold coreSize size
  rw [pow_two, Nat.mul_assoc, Nat.mul_add, Nat.mul_one, hNH, Nat.mul_add, Nat.add_mul, one_mul]
  omega

theorem trackBudget {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hL : L = N*r) : N*(L*r+1) ≤ size L := by
  have hc := coreSize_le hN hr hL
  unfold coreSize at hc
  have h : N*(L*r+1) ≤ 2*N*(L*r+1) := by rw [Nat.mul_assoc]; omega
  omega

theorem vertex_card (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) :
    Fintype.card (Vertex N L r) = size L := by
  have hc := coreSize_le hN hr hL
  have he : Fintype.card (Vertex N L r) =
      coreSize N L r + (size L-coreSize N L r) := by
    simp only [Vertex, Track, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_unit]
    unfold coreSize
    ring
  rw [he, Nat.add_sub_of_le hc]

noncomputable def vertexLabel (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) :
    Vertex N L r ≃ Fin (size L) :=
  Fintype.equivFinOfCardEq (vertex_card hN hr hL)

def heightPhi (ell : Fin N → Fin N) : Vertex N L r → Nat
  | .inl x => phi ell x
  | .inr _ => 0

theorem heightPhi_bound (ell : Fin N → Fin N) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hL : L = N*r) (x : Vertex N L r) : heightPhi ell x < size L := by
  rcases x with x|x
  · exact phi_lt_budget ell x (trackBudget hN hr hL)
  · change 0 < size L
    unfold size
    have hpos : 0 < L := by rw [hL]; exact Nat.mul_pos hN hr
    positivity

end Reach250.Gadget
end

section

namespace Reach250.Gadget
open AtlasA

variable {N L r H : Nat}

inductive TrackForward (ell : Fin N → Fin N) : Track N H → Track N H → Prop
  | rowFalse (v : Fin N) (j : Fin H) :
      TrackForward ell (v,false,j.castSucc) (v,false,j.succ)
  | rowTrue (v : Fin N) (j : Fin H) :
      TrackForward ell (v,true,j.succ) (v,true,j.castSucc)
  | vertical (v : Fin N) (side : Bool) :
      TrackForward ell (entry v side) (exit v side)
  | advance (u v : Fin N) (side : Bool) (h : (ell v).val = (ell u).val+1) :
      TrackForward ell (exit u side) (entry v side)

theorem TrackForward.delta {ell : Fin N → Fin N} {x y : Track N H}
    (h : TrackForward ell x y) : phi ell y = phi ell x+1 ∨ phi ell y = phi ell x+H := by
  cases h with
  | rowFalse v j => exact Or.inl (phi_step_false ell v j)
  | rowTrue v j => exact Or.inl (phi_step_true ell v j)
  | vertical v side => exact Or.inr (phi_vertical ell v side)
  | advance u v side h => exact Or.inl (phi_layer ell u v side h)

theorem TrackForward.increase {ell : Fin N → Fin N} {x y : Track N H}
    (hH : 0 < H) (h : TrackForward ell x y) : phi ell x < phi ell y := by
  rcases h.delta with h|h <;> omega

def LightTrack (ell : Fin N → Fin N) (A B : Graph N) (x y : Track N H) : Prop :=
  TrackForward ell x y ∧
    (x.1 = y.1 ∨ (if y.2.1 then B x.1 y.1 else A x.1 y.1) = true)

theorem LightTrack.projects {ell : Fin N → Fin N} {A B : Graph N} {x y : Track N H}
    (h : LightTrack ell A B x y) : x.1 = y.1 ∨ A x.1 y.1 = true ∨ B x.1 y.1 = true := by
  rcases h.2 with h|h
  · exact Or.inl h
  · cases hb : y.2.1
    · exact Or.inr (Or.inl (by simpa [hb] using h))
    · exact Or.inr (Or.inr (by simpa [hb] using h))

inductive Forward (ell : Fin N → Fin N) : Vertex N L r → Vertex N L r → Prop
  | track {x y : Track N (L*r)} (h : TrackForward ell x y) :
      Forward ell (onTrack x) (onTrack y)
  | relay (x : Track N (L*r)) (i : Fin (r+1)) (d : Fin L)
      (hd : d.val = 0) (hx : x.2.2.val = i.val*L) :
      Forward ell (onTrack x) (spoke i d)
  | spokeStep (i : Fin (r+1)) (d e : Fin L) (h : e.val = d.val+1) :
      Forward ell (spoke i d) (spoke i e)
  | spokeEnd (i : Fin (r+1)) (d : Fin L) (h : d.val+1 = L) :
      Forward ell (spoke i d) centre
  | branchStart (b : Bool) (d : Fin (2*L)) (h : d.val = 0) :
      Forward ell centre (branch b d)
  | branchStep (b : Bool) (d e : Fin (2*L)) (h : e.val = d.val+1) :
      Forward ell (branch b d) (branch b e)
  | leafEdge (i : Fin (size L-coreSize N L r)) :
      Forward ell centre (leaf i)

def Adj (ell : Fin N → Fin N) (x y : Vertex N L r) : Prop :=
  Forward ell x y ∨ Forward ell y x

theorem forward_ne {ell : Fin N → Fin N} {x y : Vertex N L r}
    (hH : 0 < L*r) (h : Forward ell x y) : x ≠ y := by
  cases h with
  | track h =>
    intro he
    have he' := Sum.inl.inj he
    exact (ne_of_lt (h.increase hH)) (congrArg (phi ell) he')
  | relay => simp [onTrack,spoke]
  | spokeStep i d e h =>
    intro he
    have he' : d = e := by simpa [spoke] using he
    subst e
    omega
  | spokeEnd => simp [spoke,centre]
  | branchStart => simp [centre,branch]
  | branchStep b d e h =>
    intro he
    have he' : d = e := by simpa [branch] using he
    subst e
    omega
  | leafEdge => simp [centre,leaf]

theorem adj_symm (ell : Fin N → Fin N) (x y : Vertex N L r) :
    Adj ell x y ↔ Adj ell y x := or_comm

theorem adj_irrefl (ell : Fin N → Fin N) (hH : 0 < L*r) (x : Vertex N L r) :
    ¬ Adj ell x x := by
  rintro (h|h) <;> exact forward_ne hH h rfl

def Light (ell : Fin N → Fin N) (A B : Graph N) :
    Vertex N L r → Vertex N L r → Prop
  | .inl x,.inl y => LightTrack ell A B x y
  | _,_ => False

theorem light_forward {ell : Fin N → Fin N} {A B : Graph N} {x y : Vertex N L r}
    (h : Light ell A B x y) : Forward ell x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact Forward.track h.1
  all_goals exact False.elim h

theorem light_increase {ell : Fin N → Fin N} {A B : Graph N} {x y : Vertex N L r}
    (hH : 0 < L*r) (h : Light ell A B x y) : heightPhi ell x < heightPhi ell y := by
  rcases x with x|x <;> rcases y with y|y
  · exact h.1.increase hH
  all_goals exact False.elim h

noncomputable def weight (ell : Fin N → Fin N) (A B : Graph N) (x y : Vertex N L r) : Nat := by
  classical
  exact if Light ell A B x y then heightPhi ell y-heightPhi ell x
    else if Light ell A B y x then heightPhi ell x-heightPhi ell y else size L

theorem weight_symm (ell : Fin N → Fin N) (A B : Graph N) (x y : Vertex N L r)
    (hH : 0 < L*r) : weight ell A B x y = weight ell A B y x := by
  classical
  by_cases h : Light ell A B x y
  · have hn : ¬ Light ell A B y x := fun hy =>
      (not_lt_of_ge (light_increase hH h).le) (light_increase hH hy)
    simp [weight,h,hn]
  · by_cases hy : Light ell A B y x <;> simp [weight,h,hy]

theorem weight_le (ell : Fin N → Fin N) (A B : Graph N)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (x y : Vertex N L r) :
    weight ell A B x y ≤ size L := by
  classical
  have hx := heightPhi_bound ell hN hr hL x
  have hy := heightPhi_bound ell hN hr hL y
  by_cases h : Light ell A B x y
  · simp only [weight,if_pos h]
    omega
  · by_cases h' : Light ell A B y x
    · simp only [weight,if_neg h,if_pos h']
      omega
    · simp [weight,h,h']

theorem potential_bound (ell : Fin N → Fin N) (A B : Graph N)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (x y : Vertex N L r) :
    heightPhi ell y ≤ heightPhi ell x + weight ell A B x y := by
  classical
  have hy := heightPhi_bound ell hN hr hL y
  have hH : 0 < L*r := Nat.mul_pos (by rw [hL]; exact Nat.mul_pos hN hr) hr
  simp only [weight]
  split
  · omega
  · split
    · rename_i h
      have := light_increase hH h
      omega
    · omega

theorem tight_is_light (ell : Fin N → Fin N) (A B : Graph N)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (x y : Vertex N L r)
    (he : heightPhi ell y = heightPhi ell x + weight ell A B x y) :
    Light ell A B x y := by
  classical
  have hy := heightPhi_bound ell hN hr hL y
  have hH : 0 < L*r := Nat.mul_pos (by rw [hL]; exact Nat.mul_pos hN hr) hr
  by_contra hn
  simp only [weight,if_neg hn] at he
  split at he
  · rename_i h
    have := light_increase hH h
    omega
  · omega

noncomputable def publicGraph {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) : Graph n := fun i j => by
  classical
  exact decide (Adj ell (label.symm i) (label.symm j))

theorem publicGraph_on {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) (x y : Vertex N L r) :
    publicGraph label ell (label x) (label y) = true ↔ Adj ell x y := by
  simp [publicGraph]

theorem publicGraph_simple {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) (hH : 0 < L*r) : simple (publicGraph label ell) := by
  classical
  constructor
  · intro i
    apply Bool.eq_false_iff.mpr
    simpa [publicGraph] using adj_irrefl ell hH (label.symm i)
  · intro i j
    apply Bool.eq_iff_iff.mpr
    simp only [publicGraph,decide_eq_true_eq]
    exact adj_symm _ _ _

noncomputable def publicNet {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) : Net n where
  g := publicGraph label ell
  ports i := (List.finRange n).filter (publicGraph label ell i)
  valid i := ⟨List.Nodup.filter _ (List.nodup_finRange n), by intro j; simp⟩

end Reach250.Gadget
end

section

namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) (A B : Graph N)

def liftWeight (i j : Fin n) : Nat := weight ell A B (label.symm i) (label.symm j)
def liftPhi (i : Fin n) : Nat := heightPhi ell (label.symm i)
def inLabel (v : Fin N) (side : Bool) : Fin n := label (onTrack (entry v side))
def outLabel (v : Fin N) (side : Bool) : Fin n := label (onTrack (exit v side))
def project (s : Fin N) (i : Fin n) : Fin N :=
  match label.symm i with
  | .inl x => x.1
  | .inr _ => s

def unionGraph (i j : Fin N) : Bool := A i j || B i j

theorem tight_light {x y : Vertex N L r} (hh : 0 < L*r)
    (he : Light ell A B x y) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell) (label x) (label y) := by
  classical
  apply tight_prepend (publicGraph_on label ell x y |>.mpr (Or.inl (light_forward he))) _ (tight_refl _)
  simp only [liftWeight,liftPhi,Equiv.symm_apply_apply,weight,if_pos he]
  have := light_increase hh he
  omega

theorem row_false (hh : 0 < L*r) (v : Fin N) (j : Fin (L*r+1)) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (label (onTrack (v,false,0))) (label (onTrack (v,false,j))) := by
  induction j using Fin.induction with
  | zero => exact tight_refl _
  | succ j ih =>
    exact tight_trans ih (tight_light label ell A B hh ⟨TrackForward.rowFalse v j,Or.inl rfl⟩)

theorem row_true (hh : 0 < L*r) (v : Fin N) (j : Fin (L*r+1)) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (label (onTrack (v,true,j))) (label (onTrack (v,true,0))) := by
  induction j using Fin.induction with
  | zero => exact tight_refl _
  | succ j ih =>
    exact tight_trans (tight_light label ell A B hh (x := onTrack (v,true,j.succ)) (y := onTrack (v,true,j.castSucc)) ⟨TrackForward.rowTrue v j,Or.inl rfl⟩) ih

theorem move_side (hh : 0 < L*r) (v : Fin N) (a b : Bool) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (inLabel label v a) (outLabel label v b) := by
  cases a <;> cases b
  · exact tight_light label ell A B hh ⟨TrackForward.vertical v false,Or.inl rfl⟩
  · exact row_false label ell A B hh v (Fin.last _)
  · exact row_true label ell A B hh v (Fin.last _)
  · exact tight_light label ell A B hh ⟨TrackForward.vertical v true,Or.inl rfl⟩

theorem layer_route (hh : 0 < L*r) {u v : Fin N}
    (hl : (ell v).val = (ell u).val+1) (side : Bool)
    (he : (if side then B u v else A u v) = true) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (outLabel label u side) (inLabel label v side) := by
  exact tight_light label ell A B hh
    ⟨TrackForward.advance u v side hl,Or.inr he⟩

theorem route (hh : 0 < L*r)
    (hl : ∀ u v, unionGraph A B u v = true → (ell v).val = (ell u).val+1)
    (u v : Fin N) (he : unionGraph A B u v = true) (side : Bool) :
    ∃ side', Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (inLabel label u side) (inLabel label v side') := by
  have h := hl u v he
  rcases Bool.or_eq_true_iff.mp he with hA|hB
  · exact ⟨false,tight_trans (move_side label ell A B hh u side false)
      (layer_route label ell A B hh h false hA)⟩
  · exact ⟨true,tight_trans (move_side label ell A B hh u side true)
      (layer_route label ell A B hh h true hB)⟩

theorem project_light (s : Fin N) {x y : Vertex N L r} (he : Light ell A B x y) :
    project label s (label x) = project label s (label y) ∨
      unionGraph A B (project label s (label x)) (project label s (label y)) = true := by
  rcases x with x|x <;> rcases y with y|y
  · simp only [project,Equiv.symm_apply_apply]
    rcases LightTrack.projects he with h|h|h
    · exact Or.inl h
    · exact Or.inr (by simp [unionGraph,h])
    · exact Or.inr (by simp [unionGraph,h])
  all_goals exact False.elim he

theorem distanceTest (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (s t : Fin N)
    (hs : (ell s).val = 0)
    (hl : ∀ u v, unionGraph A B u v = true → (ell v).val = (ell u).val+1)
    (hc : connected (publicGraph label ell)) :
    weightedDist (publicGraph label ell) (liftWeight label ell A B)
      (inLabel label s false) (outLabel label t false) = (ell t).val*(L*r+1)+L*r ↔
      reachable (unionGraph A B) s t := by
  have hH : 0 < L*r := Nat.mul_pos (by rw [hL]; exact Nat.mul_pos hN hr) hr
  have ht : liftPhi label ell (outLabel label t false) = (ell t).val*(L*r+1)+L*r := by
    simpa [liftPhi,outLabel,onTrack,heightPhi] using (phi_exit (H := L*r) ell t false)
  rw [← ht]
  apply dist_iff_reachable (project label s) (inLabel label) hc
  · simp [liftPhi,inLabel,onTrack,heightPhi,phi_entry,hs]
  · simp [project,inLabel,onTrack,entry]
  · simp [project,outLabel,onTrack,exit]
  · intro i j _
    exact potential_bound ell A B hN hr hL (label.symm i) (label.symm j)
  · intro i j _ he
    have h := tight_is_light ell A B hN hr hL (label.symm i) (label.symm j) he
    simpa only [Equiv.apply_symm_apply] using project_light label ell A B s h
  · exact route label ell A B hH hl
  · intro side
    exact move_side label ell A B hH t side false

end
end Reach250.Gadget
end

section

namespace Reach250.Gadget
open AtlasA
noncomputable section

inductive Hops {V : Type} (E : V → V → Prop) : V → V → Nat → Prop
  | refl (v : V) : Hops E v v 0
  | step {u v w : V} {q : Nat} : E u v → Hops E v w q → Hops E u w (q+1)

namespace Hops
variable {V : Type} {E : V → V → Prop} {u v w : V} {p q : Nat}

theorem one (h : E u v) : Hops E u v 1 := .step h (.refl v)

theorem trans (h : Hops E u v p) (g : Hops E v w q) : Hops E u w (p+q) := by
  induction h with
  | refl => simpa using g
  | step he hh ih => simpa only [Nat.add_right_comm] using Hops.step he (ih g)

theorem reverse (hs : ∀ x y, E x y → E y x) (h : Hops E u v p) : Hops E v u p := by
  induction h with
  | refl => exact .refl _
  | step he _ ih => exact ih.trans (Hops.one (hs _ _ he))

theorem to_walk {n : Nat} (g : Graph n) (f : V → Fin n)
    (hE : ∀ x y, E x y → g (f x) (f y) = true) (h : Hops E u v p) :
    ∃ xs, walk g (f u) (f v) xs ∧ xs.length = p := by
  induction h with
  | refl => exact ⟨[],⟨rfl,.singleton _⟩,rfl⟩
  | step he _ ih =>
    obtain ⟨xs,hw,hl⟩ := ih
    refine ⟨_ :: xs,⟨?_,List.isChain_cons_cons.mpr ⟨hE _ _ he,hw.2⟩⟩,by simp [hl]⟩
    simpa only [List.getLast?_cons_cons] using hw.1
end Hops

variable {N L r : Nat} (ell : Fin N → Fin N)

theorem adj_reverse (x y : Vertex N L r) (h : Adj (L := L) (r := r) ell x y) : Adj (L := L) (r := r) ell y x :=
  (adj_symm ell x y).mp h

theorem column_next (v : Fin N) (b : Bool) (j : Fin (L*r)) :
    Adj (L := L) (r := r) ell (onTrack (L := L) (r := r) (v,b,j.castSucc)) (onTrack (L := L) (r := r) (v,b,j.succ)) := by
  cases b
  · exact Or.inl (.track (.rowFalse v j))
  · exact Or.inr (.track (.rowTrue v j))

theorem column_path (v : Fin N) (b : Bool) (a q : Nat) (h : a+q ≤ L*r) :
    Hops (Adj (L := L) (r := r) ell) (onTrack (L := L) (r := r) (v,b,⟨a,by omega⟩))
      (onTrack (L := L) (r := r) (v,b,⟨a+q,by omega⟩)) q := by
  induction q with
  | zero => exact .refl _
  | succ q ih =>
    have hp := ih (by omega)
    let j : Fin (L*r) := ⟨a+q,by omega⟩
    exact hp.trans (Hops.one (column_next ell v b j))

theorem spoke_path (i : Fin (r+1)) (d : Fin L) :
    Hops (Adj (L := L) (r := r) ell) (spoke i d) centre (L-d.val) := by
  generalize hq : L-d.val = q
  induction q using Nat.strong_induction_on generalizing d with
  | h q ih =>
    by_cases he : d.val+1 = L
    · have h : q = 1 := by omega
      subst q
      rw [show L-d.val = 1 by omega]
      exact Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.spokeEnd i d he))
    · let e : Fin L := ⟨d.val+1,by omega⟩
      have hlt : L-e.val < q := by dsimp [e]; omega
      have hp := ih (L-e.val) hlt e rfl
      have h := Hops.step (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.spokeStep i d e rfl) : Adj (L := L) (r := r) ell (spoke i d) (spoke i e)) hp
      have hq' : L-e.val+1 = q := by dsimp [e]; omega
      rwa [hq'] at h

theorem branch_path (b : Bool) (d : Fin (2*L)) :
    Hops (Adj (L := L) (r := r) ell) centre (branch b d) (d.val+1) := by
  generalize hq : d.val = q
  induction q generalizing d with
  | zero =>
    exact Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.branchStart b d hq))
  | succ q ih =>
    let e : Fin (2*L) := ⟨q,by omega⟩
    have hp := ih e rfl
    have h := hp.trans (Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.branchStep b e d hq) : Adj (L := L) (r := r) ell (branch b e) (branch b d)))
    simpa [e,hq,Nat.add_assoc] using h

theorem track_centre (hL : 0 < L) (x : Track N (L*r)) :
    ∃ q ≤ 2*L, Hops (Adj (L := L) (r := r) ell) (onTrack x) centre q := by
  rcases x with ⟨v,b,j⟩
  have hj := j.isLt
  let i : Fin (r+1) := ⟨j.val/L, (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.add_mul,one_mul,Nat.mul_comm r L]; omega)⟩
  let d : Fin L := ⟨0,hL⟩
  have hbase : i.val*L ≤ j.val := Nat.div_mul_le_self _ _
  have hmod : j.val-i.val*L < L := by
    have hm := Nat.mod_lt j.val hL
    have he := Nat.mod_add_div j.val L
    dsimp [i]
    rw [Nat.mul_comm L (j.val/L)] at he
    omega
  let base : Fin (L*r+1) := ⟨i.val*L,by omega⟩
  have hp := column_path (L := L) (r := r) ell v b (i.val*L) (j.val-i.val*L) (by omega)
  have heq : (⟨i.val*L+(j.val-i.val*L),by omega⟩ : Fin (L*r+1)) = j := Fin.ext (by change i.val*L+(j.val-i.val*L) = j.val; omega)
  rw [heq] at hp
  have hto : Hops (Adj (L := L) (r := r) ell) (onTrack (L := L) (r := r) (v,b,j)) (onTrack (L := L) (r := r) (v,b,base)) (j.val-i.val*L) :=
    hp.reverse (adj_reverse ell)
  have hhub : Hops (Adj (L := L) (r := r) ell) (onTrack (L := L) (r := r) (v,b,base)) (spoke i d) 1 :=
    Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.relay _ i d rfl rfl))
  have hsp := spoke_path ell i d
  refine ⟨(j.val-i.val*L)+1+(L-d.val),by dsimp [d]; omega,hto.trans (hhub) |>.trans hsp⟩

theorem centre_bound (hL : 0 < L) (x : Vertex N L r) :
    ∃ q ≤ 2*L, Hops (Adj (L := L) (r := r) ell) x centre q := by
  rcases x with x|⟨⟨i,d⟩|⟨⟨b,d⟩|⟨u|i⟩⟩⟩
  · exact track_centre ell hL x
  · exact ⟨L-d.val,by omega,spoke_path ell i d⟩
  · exact ⟨d.val+1,by have := d.isLt; omega,(branch_path (r := r) ell b d).reverse (adj_reverse ell)⟩
  · cases u
    exact ⟨0,by omega,.refl _⟩
  · exact ⟨1,by omega,Hops.one (E := Adj (L := L) (r := r) ell) (Or.inr (Forward.leafEdge i))⟩

variable {n : Nat} (label : Vertex N L r ≃ Fin n)

theorem walk_bound (hL : 0 < L) (i j : Fin n) :
    ∃ xs, walk (publicGraph label ell) i j xs ∧ xs.length ≤ 4*L := by
  obtain ⟨p,hp,h⟩ := centre_bound ell hL (label.symm i)
  obtain ⟨q,hq,g⟩ := centre_bound ell hL (label.symm j)
  have h := h.trans (g.reverse (adj_reverse ell))
  obtain ⟨xs,hx,he⟩ := h.to_walk (publicGraph label ell) label
    (fun x y h => (publicGraph_on label ell x y).mpr h)
  simp only [Equiv.apply_symm_apply] at hx
  exact ⟨xs,hx,by omega⟩

theorem public_connected (hL : 0 < L) : connected (publicGraph label ell) := by
  intro i j
  obtain ⟨xs,hx,_⟩ := walk_bound ell label hL i j
  exact ⟨xs,hx⟩

theorem public_diameter (hL : 0 < L) : diameter (publicGraph label ell) ≤ 4*L := by
  unfold diameter
  apply csSup_le
  · exact ⟨_,label centre,label centre,rfl⟩
  · rintro d ⟨i,j,rfl⟩
    obtain ⟨xs,hx,hl⟩ := walk_bound ell label hL i j
    exact (Nat.sInf_le ⟨xs,hx,rfl⟩ : distance (publicGraph label ell) i j ≤ xs.length).trans hl

end
end Reach250.Gadget
end

section

namespace Reach250
open AtlasA

variable {n : Nat} {A : LocalProc} {N : Net n} {x y : Fin n → Bits}
  {w : Option Nat} {c : Coins n} {t : Nat} {i : Fin n}

theorem weightedInput_congr (id : Fin n → Nat) (params : List Nat)
    {u v : Fin n → Fin n → Nat} (h : ∀ j ∈ N.ports i, u i j = v i j) :
    weightedInput N id u params i = weightedInput N id v params i := by
  unfold weightedInput
  have he : (N.ports i).flatMap (fun j => [id j, u i j]) =
      (N.ports i).flatMap (fun j => [id j, v i j]) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    rw [h j hj]
  rw [he]

theorem localAt_zero_congr (h : x i = y i) :
    localAt A N x w c 0 i = localAt A N y w c 0 i := by
  simp only [localAt, h]

def delivered (N : Net n) (w : Option Nat) (j i : Fin n) (r : NodeReply) : Bits :=
  capMessage w (r.send.getD ((N.ports j).idxOf i) [])

theorem delivered_length (N : Net n) (b : Nat) (j i : Fin n) (r : NodeReply) :
    (delivered N (some b) j i r).length ≤ b := by
  simp [delivered, capMessage]

theorem localAt_succ_congr
    (self : localAt A N x w c t i = localAt A N y w c t i)
    (incoming : ∀ j ∈ N.ports i,
      delivered N w j i (localAt A N x w c t j) =
        delivered N w j i (localAt A N y w c t j)) :
    localAt A N x w c (t+1) i = localAt A N y w c (t+1) i := by
  have he : (N.ports i).map (fun j => delivered N w j i (localAt A N x w c t j)) =
      (N.ports i).map (fun j => delivered N w j i (localAt A N y w c t j)) :=
    List.map_congr_left incoming
  unfold delivered at he
  simp only [localAt, self, he]

theorem localAt_after_answer {z : Bits}
    (h : (localAt A N x w c t i).answer = some z) :
    localAt A N x w c (t+1) i = ⟨[], [], some z⟩ := by
  simp only [localAt, h]

theorem answer_stable {z : Bits}
    (h : (localAt A N x w c t i).answer = some z) (d : Nat) :
    (localAt A N x w c (t+d) i).answer = some z := by
  induction d with
  | zero => exact h
  | succ d ih => rw [Nat.add_succ, localAt_after_answer ih]

theorem byRound_pad {ok : (Fin n → Bits) → Prop}
    (h : byRound A N x w t ok c) (d : Nat) :
    byRound A N x w (t+d) ok c := by
  obtain ⟨a, ha, hok⟩ := h
  exact ⟨a, fun j => answer_stable (ha j) d, hok⟩

theorem region_congr (R : Nat → Fin n → Prop) (d : Nat)
    (start : ∀ i, R 0 i → localAt A N x w c t i = localAt A N y w c t i)
    (shrink : ∀ u < d, ∀ i, R (u+1) i → R u i)
    (boundary : ∀ u < d, ∀ i, R (u+1) i → ∀ j ∈ N.ports i, ¬ R u j →
      delivered N w j i (localAt A N x w c (t+u) j) =
        delivered N w j i (localAt A N y w c (t+u) j)) :
    ∀ i, R d i → localAt A N x w c (t+d) i = localAt A N y w c (t+d) i := by
  induction d with
  | zero => exact start
  | succ d ih =>
    have prev := ih (fun u hu => shrink u (Nat.lt_succ_of_lt hu))
      (fun u hu => boundary u (Nat.lt_succ_of_lt hu))
    intro i hi
    rw [Nat.add_succ]
    apply localAt_succ_congr (prev i (shrink d (Nat.lt_succ_self d) i hi))
    intro j hj
    by_cases h : R d j
    · rw [prev j h]
    · exact boundary d (Nat.lt_succ_self d) i hi j hj h

theorem block_locality (dep col : Fin n → Nat) {L H d : Nat}
    (hL : 0 < L) (hd : d ≤ L)
    (hdep : ∀ i, ∀ j ∈ N.ports i, dep i ≤ dep j + 1)
    (hcol : ∀ i, ∀ j ∈ N.ports i, dep i < L → dep j < L → col j ≤ col i + 1)
    (initial : ∀ i, 0 < dep i ∨ col i + t < H →
      localAt A N x w c t i = localAt A N y w c t i)
    (hi : dep i = 0) (hzone : col i + t + d < H) :
    localAt A N x w c (t+d) i = localAt A N y w c (t+d) i := by
  let R := fun u j => u < dep j ∨ (dep j < L ∧ col j + t + u < H)
  refine region_congr R d ?_ ?_ ?_ i (Or.inr ⟨by omega, hzone⟩)
  · intro j hj
    apply initial j
    unfold R at hj
    omega
  · intro u hu j hj
    unfold R at hj ⊢
    omega
  · intro u hu j hj k hk outside
    exfalso
    unfold R at hj outside
    have hstep := hdep j k hk
    have hstep' := hcol j k hk
    have hklt : dep k < L := by omega
    by_cases hjlt : dep j < L
    · have := hstep' hjlt hklt
      omega
    · omega

theorem central_replay (dep : Fin n → Nat) (d : Nat)
    (initial : ∀ i, 0 < dep i →
      localAt A N x w c t i = localAt A N y w c t i)
    (trace : ∀ u < d, ∀ i, 0 < dep i → ∀ j ∈ N.ports i, dep j = 0 →
      delivered N w j i (localAt A N x w c (t+u) j) =
        delivered N w j i (localAt A N y w c (t+u) j)) :
    ∀ i, 0 < dep i → localAt A N x w c (t+d) i = localAt A N y w c (t+d) i := by
  apply region_congr (fun _ j => 0 < dep j) d initial (fun _ _ _ h => h)
  intro u hu j hj k hk outside
  exact trace u hu j hj k hk (Nat.eq_zero_of_not_pos outside)

end Reach250
end

section

namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r H : Nat}

def dep : Vertex N L r → Nat
  | .inl _ => 0
  | .inr (.inl (_,d)) => d.val
  | .inr (.inr _) => L

def col : Vertex N L r → Nat
  | .inl x => x.2.2.val
  | .inr (.inl (i,_)) => i.val*L
  | .inr (.inr _) => 0

theorem col_le (x : Vertex N L r) : col x ≤ L*r := by
  rcases x with x|⟨⟨i,d⟩|x⟩
  · exact Nat.le_of_lt_succ x.2.2.isLt
  · change i.val*L ≤ L*r
    rw [Nat.mul_comm L r]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
  · simp [col]

theorem TrackForward.column {ell : Fin N → Fin N} {x y : Track N H}
    (h : TrackForward ell x y) :
    x.2.2.val ≤ y.2.2.val+1 ∧ y.2.2.val ≤ x.2.2.val+1 := by
  cases h <;> simp [entry,exit] <;> omega

theorem forward_depth {ell : Fin N → Fin N} {x y : Vertex N L r}
    (he : Forward ell x y) : dep x ≤ dep y+1 ∧ dep y ≤ dep x+1 := by
  cases he <;> simp [dep,onTrack,spoke,centre,branch,leaf] at * <;> omega

theorem forward_col {ell : Fin N → Fin N} {x y : Vertex N L r}
    (he : Forward ell x y) (hx : dep x < L) (hy : dep y < L) :
    col x ≤ col y+1 ∧ col y ≤ col x+1 := by
  cases he with
  | track he => exact he.column
  | relay x i d hd hcol => simp [col,onTrack,spoke,hcol]
  | spokeStep i d e h => simp [col,spoke]
  | spokeEnd i d h => simp [dep,centre] at hy
  | branchStart b d h => simp [dep,centre] at hx
  | branchStep b d e h => simp [dep,branch] at hx
  | leafEdge i => simp [dep,centre] at hx

theorem adj_depth {ell : Fin N → Fin N} {x y : Vertex N L r} (he : Adj ell x y) :
    dep x ≤ dep y+1 ∧ dep y ≤ dep x+1 := by
  rcases he with h|h
  · exact forward_depth h
  · exact (forward_depth h).symm

theorem adj_col {ell : Fin N → Fin N} {x y : Vertex N L r} (he : Adj ell x y)
    (hx : dep x < L) (hy : dep y < L) : col x ≤ col y+1 ∧ col y ≤ col x+1 := by
  rcases he with h|h
  · exact forward_col h hx hy
  · exact (forward_col h hy hx).symm

def hub (hL : 0 < L) (i : Fin (r+1)) : Vertex N L r := spoke i ⟨0,hL⟩
def firstSpoke (hL : 1 < L) (i : Fin (r+1)) : Vertex N L r := spoke i ⟨1,hL⟩

theorem positive_boundary (hL : 1 < L) {ell : Fin N → Fin N} {x y : Vertex N L r}
    (hx : dep x = 0) (hy : 0 < dep y) (he : Adj ell x y) :
    ∃ i, x = hub (by omega) i ∧ y = firstSpoke hL i := by
  rcases he with he|he
  · cases he with
    | track h => simp [dep,onTrack] at hy
    | relay x i d hd hcol => simp [dep,spoke,hd] at hy
    | spokeStep i d e h =>
      simp only [dep,spoke] at hx hy
      refine ⟨i,?_,?_⟩
      · unfold hub; congr 1; exact Fin.ext hx
      · unfold firstSpoke; congr 1; exact Fin.ext (by change e.val = 1; omega)
    | spokeEnd i d h =>
      simp only [dep,spoke] at hx
      omega
    | branchStart b d h => simp [dep,centre] at hx; omega
    | branchStep b d e h => simp [dep,branch] at hx; omega
    | leafEdge i => simp [dep,centre] at hx; omega
  · cases he <;> simp [dep,onTrack,spoke,centre,branch,leaf] at hx hy <;> omega

theorem lightTrack_left_congr (ell : Fin N → Fin N) (A B B' : Graph N)
    (x y : Track N H) (hcol : x.2.2.val ≠ H ∨ y.2.2.val ≠ H) :
    LightTrack ell A B x y ↔ LightTrack ell A B' x y := by
  constructor <;> intro he
  all_goals
    obtain ⟨hf,he⟩ := he
    refine ⟨hf,?_⟩
    cases hf with
    | rowFalse v j => exact Or.inl rfl
    | rowTrue v j => exact Or.inl rfl
    | vertical v side => exact Or.inl rfl
    | advance u v side hs =>
      cases side
      · exact he
      · simp [entry,exit,endCol] at hcol

theorem lightTrack_right_congr (ell : Fin N → Fin N) (A A' B : Graph N)
    (x y : Track N H) (hcol : x.2.2.val ≠ 0 ∨ y.2.2.val ≠ 0) :
    LightTrack ell A B x y ↔ LightTrack ell A' B x y := by
  constructor <;> intro he
  all_goals
    obtain ⟨hf,he⟩ := he
    refine ⟨hf,?_⟩
    cases hf with
    | rowFalse v j => exact Or.inl rfl
    | rowTrue v j => exact Or.inl rfl
    | vertical v side => exact Or.inl rfl
    | advance u v side hs =>
      cases side
      · simp [entry,exit,endCol] at hcol
      · exact he

theorem light_left_congr (ell : Fin N → Fin N) (A B B' : Graph N)
    (x y : Vertex N L r) (hcol : col x ≠ L*r ∨ col y ≠ L*r) :
    Light ell A B x y ↔ Light ell A B' x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact lightTrack_left_congr ell A B B' x y hcol
  all_goals rfl

theorem light_right_congr (ell : Fin N → Fin N) (A A' B : Graph N)
    (x y : Vertex N L r) (hcol : col x ≠ 0 ∨ col y ≠ 0) :
    Light ell A B x y ↔ Light ell A' B x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact lightTrack_right_congr ell A A' B x y hcol
  all_goals rfl

theorem weight_left_congr (ell : Fin N → Fin N) (A B B' : Graph N)
    (x y : Vertex N L r) (hx : col x ≠ L*r) :
    weight ell A B x y = weight ell A B' x y := by
  classical
  simp only [weight,light_left_congr ell A B B' x y (Or.inl hx),
    light_left_congr ell A B B' y x (Or.inr hx)]

theorem weight_right_congr (ell : Fin N → Fin N) (A A' B : Graph N)
    (x y : Vertex N L r) (hx : col x ≠ 0) :
    weight ell A B x y = weight ell A' B x y := by
  classical
  simp only [weight,light_right_congr ell A A' B x y (Or.inl hx),
    light_right_congr ell A A' B y x (Or.inr hx)]

theorem central_weight_congr (ell : Fin N → Fin N) (A A' B B' : Graph N)
    (x y : Vertex N L r) (hx : 0 < dep x) :
    weight ell A B x y = weight ell A' B' x y := by
  classical
  rcases x with x|x
  · simp [dep] at hx
  · rcases y with y|y <;> simp [weight,Light]

end
end Reach250.Gadget
end

section

namespace Reach250
open AtlasA

def AtLinearWeights : Prop :=
  ∃ (A : LocalProc) (B K c : Nat), ∀ (n : Nat) (N : Net n) (id : Fin n → Nat)
    (w : Fin n → Fin n → Nat) (s : Fin n), 2 ≤ n → simple N.g → connected N.g →
    idOK id → weightsOK 1 N.g w →
    protocol A N (weightedInput N id w [1,id s]) (some (B*logSize n))
      (K*(Nat.sqrt n + diameter N.g)*logSize n^c)
      (1-1/(n:ℚ)^3) (fun y => ∀ i, y i = bin (weightedDist N.g w s i))

theorem id_succ_ok (n : Nat) : idOK (fun i : Fin n => i.val + 1) := by
  constructor
  · intro i j hij
    apply Fin.ext
    exact Nat.succ.inj hij
  · intro i
    have lim : n ≤ n^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt i.isLt)
    exact ⟨Nat.succ_pos _, Nat.le_trans i.isLt lim⟩

theorem success_bound {n : Nat} (hn : 2 ≤ n) : (2:ℚ)/3 ≤ 1-1/(n:ℚ)^3 := by
  have h2 : (2:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have h8 : (8:ℚ) ≤ (n:ℚ)^3 := by
    have := pow_le_pow_left₀ (show (0:ℚ) ≤ 2 by decide) h2 3
    exact this
  have hu := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by decide)
    (show (0:ℚ) < 8 by decide) h8
  linarith

theorem bin_injective : Function.Injective AtlasA.bin := by
  intro a b hab
  have len := congrArg List.length hab
  simp [AtlasA.bin] at len
  unfold AtlasA.bin at hab
  rw [← len] at hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < a.log2+1
  · exact List.map_inj_left.mp hab i (by simpa using h)
  · have ha : a < 2^i := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : b < 2^i := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]

theorem read_decision {n : Nat} {A : LocalProc} {N : Net n} {x : Fin n → Bits}
    {W : Option Nat} {c : Coins n} {T : Nat} {s t : Fin n} {w : Fin n → Fin n → Nat}
    (good : byRound A N x W T (fun y => ∀ i, y i = bin (weightedDist N.g w s i)) c)
    (target : Nat) :
    ((localAt A N x W c T t).answer = some (bin target) ↔ weightedDist N.g w s t = target) := by
  obtain ⟨y, hy, correct⟩ := good
  rw [hy t, correct t, Option.some.injEq]
  exact bin_injective.eq_iff

end Reach250
end

section

namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r)
    (ell : Fin N → Fin N) (A B : Graph N)

def net : Net (size L) := publicNet (vertexLabel hN hr hL) ell
def weights : Fin (size L) → Fin (size L) → Nat := liftWeight (vertexLabel hN hr hL) ell A B
def src (s : Fin N) : Fin (size L) := inLabel (vertexLabel hN hr hL) s false
def dst (t : Fin N) : Fin (size L) := outLabel (vertexLabel hN hr hL) t false

include hN hr hL in
theorem L_pos : 0 < L := by rw [hL]; exact Nat.mul_pos hN hr
include hN hr hL in
theorem H_pos : 0 < L*r := Nat.mul_pos (L_pos hN hr hL) hr

include hN hr hL in
theorem size_ge_two : 2 ≤ size L := by
  have hp : 1 ≤ L := L_pos hN hr hL
  have hm : 1 ≤ L^2 := Nat.one_le_pow _ _ hp
  unfold size
  omega

theorem net_simple : simple (net hN hr hL ell).g :=
  publicGraph_simple _ _ (H_pos hN hr hL)

theorem net_connected : connected (net hN hr hL ell).g :=
  public_connected ell _ (L_pos hN hr hL)

theorem net_diameter : diameter (net hN hr hL ell).g ≤ 4*L :=
  public_diameter ell _ (L_pos hN hr hL)

theorem net_weightsOK : weightsOK 1 (net hN hr hL ell).g (weights hN hr hL ell A B) := by
  intro i j _
  constructor
  · exact weight_symm ell A B _ _ (H_pos hN hr hL)
  · rw [pow_one]
    exact weight_le ell A B hN hr hL ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j)

theorem net_distance_iff (s t : Fin N) (hs : (ell s).val = 0)
    (hl : ∀ u v, unionGraph A B u v = true → (ell v).val = (ell u).val+1) :
    weightedDist (net hN hr hL ell).g (weights hN hr hL ell A B)
      (src hN hr hL s) (dst hN hr hL t) = (ell t).val*(L*r+1)+L*r ↔
      reachable (unionGraph A B) s t := by
  exact distanceTest (vertexLabel hN hr hL) ell A B hN hr hL s t hs hl
    (net_connected hN hr hL ell)

def netId (i : Fin (size L)) : Nat := i.val+1

def netDep (i : Fin (size L)) : Nat := dep ((vertexLabel hN hr hL).symm i)
def netCol (i : Fin (size L)) : Nat := col ((vertexLabel hN hr hL).symm i)
def netRightCol (i : Fin (size L)) : Nat := L*r-netCol hN hr hL i

theorem net_dep_step (i j : Fin (size L)) (he : j ∈ (net hN hr hL ell).ports i) :
    netDep hN hr hL i ≤ netDep hN hr hL j+1 := by
  have he' := ((net hN hr hL ell).valid i).2 j |>.mp he
  have ha : Adj ell ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j) := by
    simpa [net,publicNet,publicGraph] using he'
  exact (adj_depth ha).1

theorem net_col_step (i j : Fin (size L)) (he : j ∈ (net hN hr hL ell).ports i)
    (hi : netDep hN hr hL i < L) (hj : netDep hN hr hL j < L) :
    netCol hN hr hL j ≤ netCol hN hr hL i+1 ∧
    netRightCol hN hr hL j ≤ netRightCol hN hr hL i+1 := by
  have he' := ((net hN hr hL ell).valid i).2 j |>.mp he
  have ha : Adj ell ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j) := by
    simpa [net,publicNet,publicGraph] using he'
  have hc := adj_col ha hi hj
  have hci := col_le ((vertexLabel hN hr hL).symm i)
  have hcj := col_le ((vertexLabel hN hr hL).symm j)
  have h1 := hc.1
  unfold netRightCol netCol
  exact ⟨hc.2,by omega⟩

theorem initial_left_congr (B' : Graph N) (s : Fin N) (i : Fin (size L))
    (hi : netCol hN hr hL i ≠ L*r) :
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
      [1,netId (src hN hr hL s)] i =
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B')
      [1,netId (src hN hr hL s)] i := by
  apply weightedInput_congr
  intro j _
  exact weight_left_congr ell A B B' _ _ hi

theorem initial_right_congr (A' : Graph N) (s : Fin N) (i : Fin (size L))
    (hi : netCol hN hr hL i ≠ 0) :
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
      [1,netId (src hN hr hL s)] i =
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A' B)
      [1,netId (src hN hr hL s)] i := by
  apply weightedInput_congr
  intro j _
  exact weight_right_congr ell A A' B _ _ hi

theorem initial_centre_congr (A' B' : Graph N) (s : Fin N) (i : Fin (size L))
    (hi : 0 < netDep hN hr hL i) :
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
      [1,netId (src hN hr hL s)] i =
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A' B')
      [1,netId (src hN hr hL s)] i := by
  apply weightedInput_congr
  intro j _
  exact central_weight_congr ell A A' B B' _ _ hi

end
end Reach250.Gadget
end

section

namespace Reach250.Scaling
open AtlasA Gadget

theorem logSize_two_pow {m : Nat} (hm : 0 < m) : logSize (2^m) = m + 1 := by
  have h : 1 < (2 : Nat)^m := Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) hm
  unfold logSize
  apply congrArg Nat.succ
  apply (Nat.log2_eq_iff (Nat.succ_ne_zero _)).mpr
  rw [pow_succ]
  omega

theorem square_le_two_pow (j : Nat) (hj : 6 ≤ j) : (j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    have h : (j+1+1)^2 ≤ (j+1)^2 * 2 := by nlinarith
    exact h.trans (Nat.mul_le_mul_right 2 ih)

theorem monomial_le_two_pow (A d k : Nat) (hk : 2^(A+d+6) ≤ k) : A*k^d ≤ 2^k := by
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide)) hk).ne'
  have hj : A+d+6 ≤ k.log2 := (Nat.le_log2 hk0).mpr hk
  have hpow : 2^k.log2 ≤ k := (Nat.le_log2 hk0).mp le_rfl
  have he : A + (k.log2+1)*d ≤ k := by
    calc
      _ ≤ (k.log2+1)*A + (k.log2+1)*d :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = (k.log2+1)*(A+d) := (Nat.mul_add ..).symm
      _ ≤ (k.log2+1)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^k.log2 := square_le_two_pow _ (by omega)
      _ ≤ k := hpow
  calc
    A*k^d ≤ 2^A * (2^(k.log2+1))^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_log2_self.le d)
    _ = 2^(A+(k.log2+1)*d) := by rw [Nat.pow_add 2 A, Nat.pow_mul 2 _ d]
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) he

def PolyBound (f : Nat → Nat) : Prop := ∃ A d : Nat, ∀ k ≥ 1, f k ≤ A*k^d

namespace PolyBound
variable {f g : Nat → Nat}

theorem const (c : Nat) : PolyBound (fun _ => c) :=
  ⟨c, 0, by intro k _; simp⟩

theorem linear : PolyBound (fun k => k) :=
  ⟨1, 1, by intro k _; simp⟩

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun k => f k + g k) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A+B,d+e,?_⟩
  intro k hk
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))
    ((hb k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun k => f k * g k) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A*B,d+e,?_⟩
  intro k hk
  rw [pow_add, mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (ha k hk) (hb k hk)

theorem pow (hf : PolyBound f) (e : Nat) : PolyBound (fun k => f k ^ e) := by
  obtain ⟨A,d,ha⟩ := hf
  refine ⟨A^e,d*e,?_⟩
  intro k hk
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (ha k hk) _

theorem eventually_le_two_pow (hf : PolyBound f) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, f k ≤ 2^k := by
  obtain ⟨A,d,ha⟩ := hf
  refine ⟨2^(A+d+6), ?_⟩
  intro k hk
  exact (ha k (le_trans (Nat.pow_pos (by decide)) hk)).trans (monomial_le_two_pow A d k hk)

end PolyBound

def r (k : Nat) := 2^k
def N (k : Nat) := 2^(393216*k)
def L (k : Nat) := N k*r k
def H (k : Nat) := L k*r k
def n (k : Nat) := size (L k)
def T (k : Nat) := H k/4
def blocks (k : Nat) := r k/4

theorem r_pos (k : Nat) : 1 ≤ r k := Nat.pow_pos (by decide)
theorem N_pos (k : Nat) : 1 ≤ N k := Nat.pow_pos (by decide)

theorem L_pow (k : Nat) : L k = 2^(393217*k) := by
  unfold L N r
  rw [← pow_add]
  congr 1 <;> omega

theorem n_pow (k : Nat) : n k = 2^(4+786434*k) := by
  unfold n size
  rw [L_pow,← pow_mul,show (16:Nat)=2^4 by decide,← pow_add]
  congr 1 <;> omega

theorem log_n (k : Nat) : logSize (n k) = 786434*k+5 := by
  rw [n_pow,logSize_two_pow (by omega)]
  omega

theorem sqrt_n (k : Nat) : Nat.sqrt (n k) = 4*L k := by
  unfold n size
  rw [show 16*L k^2 = (4*L k)^2 by ring, Nat.sqrt_eq']

theorem r_ge_four (k : Nat) (hk : 2 ≤ k) : 4 ≤ r k :=
  Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hk

theorem four_dvd_r (k : Nat) (hk : 2 ≤ k) : 4 ∣ r k := by
  refine ⟨2^(k-2),?_⟩
  unfold r
  calc
    (2:Nat)^k = 2^(2+(k-2)) := by congr 1 <;> omega
    _ = 4*2^(k-2) := by rw [pow_add]; rfl

theorem T_blocks (k : Nat) (hk : 2 ≤ k) : T k = L k*blocks k := by
  unfold T H blocks
  exact Nat.mul_div_assoc _ (four_dvd_r k hk)

theorem n_ge_two (k : Nat) : 2 ≤ n k := by
  exact size_ge_two (N_pos k) (r_pos k) rfl

theorem block_count (k : Nat) (hk : 2 ≤ k) : blocks k+1 ≤ r k := by
  have h := r_ge_four k hk
  unfold blocks
  omega

theorem time_fit (k K c D : Nat) (hd : D ≤ 4*L k)
    (h : 32*K*logSize (n k)^c ≤ r k) :
    K*(Nat.sqrt (n k)+D)*logSize (n k)^c ≤ T k := by
  rw [sqrt_n]
  have hm : 4*L k+D ≤ 8*L k := by omega
  have hb : K*(4*L k+D)*logSize (n k)^c ≤ K*(8*L k)*logSize (n k)^c :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  unfold T H
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    _ ≤ (K*(8*L k)*logSize (n k)^c)*4 := Nat.mul_le_mul_right _ hb
    _ = L k*(32*K*logSize (n k)^c) := by ring
    _ ≤ L k*r k := Nat.mul_le_mul_left _ h

end Reach250.Scaling
end

section

namespace Reach250.Root
open AtlasA Reach285 Reach285.RecGraph Reach250.Gadget Reach250.Shared Reach250.Scaling
noncomputable section

variable (k : Nat) (hk : 1 ≤ k)

private theorem rootN_pos : 1 ≤ nRoot k := N_pos k
private theorem rootL_eq : L k = nRoot k*r k := rfl

def rootNet : Net (n k) :=
  net (rootN_pos k) (r_pos k) (rootL_eq k) (rootLayer k hk)

def rootWeight (a : AliceRaw k) (b : BobRaw k) : Fin (n k) → Fin (n k) → Nat :=
  weights (rootN_pos k) (r_pos k) (rootL_eq k) (rootLayer k hk) (rootLeft k hk a) (rootRight k hk b)

def rootSSSPSource : Fin (n k) := src (rootN_pos k) (r_pos k) (rootL_eq k) (rootSource k hk)
def rootSSSPSink : Fin (n k) := dst (rootN_pos k) (r_pos k) (rootL_eq k) (rootSink k hk)
def rootTarget : Nat := RecGraph.length (rootTree k).shape*(H k+1)+H k

theorem rootUnion (a : AliceRaw k) (b : BobRaw k) :
    unionGraph (rootLeft k hk a) (rootRight k hk b) = rootGraph k hk a b := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [unionGraph, Bool.or_eq_true]
  exact (rootGraph_union k hk a b i j).symm

theorem rootNet_legal (a : AliceRaw k) (b : BobRaw k) :
    simple (rootNet k hk).g ∧ connected (rootNet k hk).g ∧
    diameter (rootNet k hk).g ≤ 4*L k ∧ weightsOK 1 (rootNet k hk).g (rootWeight k hk a b) :=
  ⟨net_simple (rootN_pos k) (r_pos k) (rootL_eq k) _,net_connected (rootN_pos k) (r_pos k) (rootL_eq k) _,
    net_diameter (rootN_pos k) (r_pos k) (rootL_eq k) _,net_weightsOK (rootN_pos k) (r_pos k) (rootL_eq k) _ _ _⟩

theorem rootDistance_iff (a : AliceRaw k) (b : BobRaw k) :
    weightedDist (rootNet k hk).g (rootWeight k hk a b) (rootSSSPSource k hk) (rootSSSPSink k hk)
      = rootTarget k ↔ reachable (rootGraph k hk a b) (rootSource k hk) (rootSink k hk) := by
  have h := net_distance_iff (rootN_pos k) (r_pos k) (L := L k) (rootL_eq k) (rootLayer k hk)
    (rootLeft k hk a) (rootRight k hk b) (rootSource k hk) (rootSink k hk)
    (rootLayer_source k hk) (by rw [rootUnion k hk a b]; exact rootGraph_layer k hk a b)
  rw [rootLayer_sink, rootUnion k hk a b] at h
  exact h

theorem rootSample_distance (z : Bool) (x : Support H0_pos candidates_pos (rootTree k) z) :
    weightedDist (rootNet k hk).g (rootWeight k hk x.val.2.1 x.val.2.2)
      (rootSSSPSource k hk) (rootSSSPSink k hk) = rootTarget k ↔ z = true :=
  (rootDistance_iff k hk _ _).trans (rootGraph_correct k hk z x)

end
end Reach250.Root
end

section

namespace Reach250.Fixed
open AtlasA Reach285
open scoped Classical
noncomputable section

abbrev Word (W : Nat) := Fin (W+1) → Bool

def encode (W : Nat) (xs : Bits) : Word W :=
  fun j => if h : j.val < xs.length then xs[j.val] else decide (j.val = xs.length)

theorem encode_inj {W : Nat} {xs ys : Bits} (hx : xs.length ≤ W) (hy : ys.length ≤ W)
    (h : encode W xs = encode W ys) : xs = ys := by
  have hl : xs.length = ys.length := by
    rcases lt_trichotomy xs.length ys.length with hlt|he|hgt
    · have hh := congrFun h (⟨ys.length, by omega⟩ : Fin (W+1))
      simp [encode, show ¬ys.length < xs.length by omega, show ys.length ≠ xs.length by omega] at hh
    · exact he
    · have hh := congrFun h (⟨xs.length, by omega⟩ : Fin (W+1))
      simp [encode, show ¬xs.length < ys.length by omega, show xs.length ≠ ys.length by omega] at hh
  apply List.ext_getElem hl
  intro i hi hj
  have hh := congrFun h (⟨i,by omega⟩ : Fin (W+1))
  simpa only [encode, dif_pos hi, dif_pos hj] using hh

theorem word_width (W : Nat) : Fits (Word W) (W+1) := by
  unfold Fits Word
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

variable {R X Z A B : Type}
abbrev Hist (A B : Type) (i : Nat) := History Unit Unit A B i

def ideal (a : Nat → R → X → Z → A) (b : Nat → R → X → Z → B)
    (i : Nat) (r : R) (x : X) (z : Z) : Hist A B i :=
  ((),fun j => ((),a j.val r x z,b j.val r x z))

theorem ideal_old (a : Nat → R → X → Z → A) (b : Nat → R → X → Z → B)
    {i : Nat} {r : R} {x x' : X} {z z' : Z}
    (h : ideal a b i r x z = ideal a b i r x' z') (j : Fin i) :
    a j.val r x z = a j.val r x' z' ∧ b j.val r x z = b j.val r x' z' := by
  have hj := congrArg (fun t : Hist A B i => (t.2 j).2) h
  exact ⟨congrArg Prod.fst hj,congrArg Prod.snd hj⟩

variable (a : Nat → R → X → Z → A) (b : Nat → R → X → Z → B)

def left [Inhabited A] (i : Nat) (r : R) (p : Hist A B i) (x : X) : A :=
  if h : ∃ z, ideal a b i r x z = p then a i r x (Classical.choose h) else default

def right [Inhabited B] (i : Nat) (r : R) (p : Hist A B i) (z : Z) : B :=
  if h : ∃ x, ideal a b i r x z = p then b i r (Classical.choose h) z else default

def protocol [Inhabited A] [Inhabited B] : Rounds R X Z Unit Unit A B where
  pre := fun _ _ _ => ()
  short := fun _ _ _ _ _ => ()
  sendA := fun i r p _ x => left a b i r p x
  sendB := fun i r p _ z => right a b i r p z
  pre_rect := fun _ _ _ _ _ _ => rfl
  short_rect := fun _ _ _ _ _ _ _ _ => rfl

theorem left_ideal [Inhabited A]
    (unique : ∀ i r x z z', ideal a b i r x z = ideal a b i r x z' →
      a i r x z = a i r x z') (i : Nat) (r : R) (x : X) (z : Z) :
    left a b i r (ideal a b i r x z) x = a i r x z := by
  unfold left
  have ex : ∃ z', ideal a b i r x z' = ideal a b i r x z := ⟨z,rfl⟩
  rw [dif_pos ex]
  exact unique i r x _ z (Classical.choose_spec ex)

theorem right_ideal [Inhabited B]
    (unique : ∀ i r x x' z, ideal a b i r x z = ideal a b i r x' z →
      b i r x z = b i r x' z) (i : Nat) (r : R) (x : X) (z : Z) :
    right a b i r (ideal a b i r x z) z = b i r x z := by
  unfold right
  have ex : ∃ x', ideal a b i r x' z = ideal a b i r x z := ⟨x,rfl⟩
  rw [dif_pos ex]
  exact unique i r _ x z (Classical.choose_spec ex)

theorem protocol_trace [Inhabited A] [Inhabited B]
    (ha : ∀ i r x z z', ideal a b i r x z = ideal a b i r x z' →
      a i r x z = a i r x z')
    (hb : ∀ i r x x' z, ideal a b i r x z = ideal a b i r x' z →
      b i r x z = b i r x' z)
    (i : Nat) (r : R) (x : X) (z : Z) :
    (protocol a b).trace i r x z = ideal a b i r x z := by
  induction i with
  | zero =>
    change ((),fun j : Fin 0 => Fin.elim0 j) = ideal a b 0 r x z
    exact Prod.ext rfl (funext fun j => Fin.elim0 j)
  | succ i ih =>
    rw [Rounds.trace,ih]
    change ((), Fin.snoc (α := fun _ : Fin (i+1) => Unit × A × B) (ideal a b i r x z).2
      ((),left a b i r (ideal a b i r x z) x,right a b i r (ideal a b i r x z) z)) = _
    rw [left_ideal a b ha,right_ideal a b hb]
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [ideal]
    · simp [ideal]

end
end Reach250.Fixed
end

section

namespace Reach250
open AtlasA

variable {n : Nat} {P : LocalProc} {net : Net n}
  {x y : Fin n → Bits} {w : Option Nat} {c : Coins n}

def BoundaryEq (dep : Fin n → Nat) (t : Nat) : Prop :=
  ∀ u < t, ∀ i, 0 < dep i → ∀ j ∈ net.ports i, dep j = 0 →
    delivered net w j i (localAt P net x w c u j) =
    delivered net w j i (localAt P net y w c u j)

theorem boundaryEq_mono {dep : Fin n → Nat} {t u : Nat} (hu : u ≤ t)
    (h : BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep t) :
    BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep u := by
  intro v hv i hi j hj h0
  exact h v (hv.trans_le hu) i hi j hj h0

theorem known_at_blocks (dep col : Fin n → Nat) {L H : Nat} (hL : 0 < L)
    (hdep : ∀ i, ∀ j ∈ net.ports i, dep i ≤ dep j+1)
    (hcol : ∀ i, ∀ j ∈ net.ports i, dep i < L → dep j < L → col j ≤ col i+1)
    (hinit : ∀ i, 0 < dep i ∨ col i < H → x i = y i)
    (b : Nat)
    (htrace : BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep (b*L)) :
    ∀ i, 0 < dep i ∨ col i+b*L < H →
      localAt P net x w c (b*L) i = localAt P net y w c (b*L) i := by
  induction b with
  | zero =>
    intro i hi
    simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
    exact localAt_zero_congr (hinit i hi)
  | succ b ih =>
    have htime : (b+1)*L = b*L+L := by rw [Nat.add_mul, Nat.one_mul]
    have hprev := ih (boundaryEq_mono (by rw [htime]; omega) htrace)
    intro i hi
    by_cases h : 0 < dep i
    · have hcentral := central_replay (A := P) (N := net) (x := x) (y := y)
        (w := w) (c := c) (t := 0) dep ((b+1)*L)
        (fun v hv => localAt_zero_congr (hinit v (Or.inl hv)))
        (by simpa only [BoundaryEq, Nat.zero_add] using htrace) i h
      simpa only [Nat.zero_add] using hcentral
    · rw [htime]
      exact block_locality dep col hL le_rfl hdep hcol hprev (by omega) (by rw [htime] at hi; omega)

theorem known_in_block (dep col : Fin n → Nat) {L H : Nat} (hL : 0 < L)
    (hdep : ∀ i, ∀ j ∈ net.ports i, dep i ≤ dep j+1)
    (hcol : ∀ i, ∀ j ∈ net.ports i, dep i < L → dep j < L → col j ≤ col i+1)
    (hinit : ∀ i, 0 < dep i ∨ col i < H → x i = y i)
    (b d : Nat) (hd : d ≤ L)
    (htrace : BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep (b*L))
    (i : Fin n) (hi : dep i = 0) (hzone : col i+b*L+d < H) :
    localAt P net x w c (b*L+d) i = localAt P net y w c (b*L+d) i :=
  block_locality dep col hL hd hdep hcol
    (known_at_blocks dep col hL hdep hcol hinit b htrace) hi hzone

end Reach250
end

section

namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r)
  (ell : Fin N → Fin N) (A B : Graph N) (s : Fin N)

def init : Fin (size L) → Bits :=
  weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
    [1,netId (src hN hr hL s)]

def hubLabel (i : Fin (r+1)) : Fin (size L) :=
  vertexLabel hN hr hL (hub (L_pos hN hr hL) i)

def firstLabel (h : 1 < L) (i : Fin (r+1)) : Fin (size L) :=
  vertexLabel hN hr hL (firstSpoke h i)

theorem hubDep (i : Fin (r+1)) :
    netDep hN hr hL (hubLabel hN hr hL i) = 0 := by
  simp [netDep, hubLabel, hub, dep, spoke]

theorem hubCol (i : Fin (r+1)) :
    netCol hN hr hL (hubLabel hN hr hL i) = i.val*L := by
  simp [netCol, hubLabel, hub, col, spoke]

theorem boundary_labels (h : 1 < L) (i j : Fin (size L))
    (hi : 0 < netDep hN hr hL i) (hj : netDep hN hr hL j = 0)
    (he : j ∈ (net hN hr hL ell).ports i) :
    ∃ a, j = hubLabel hN hr hL a ∧ i = firstLabel hN hr hL h a := by
  have he' := ((net hN hr hL ell).valid i).2 j |>.mp he
  have ha : Adj ell ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j) := by
    simpa [net,publicNet,publicGraph] using he'
  obtain ⟨a, hja, hia⟩ := positive_boundary h hj hi (adj_reverse ell _ _ ha)
  refine ⟨a,?_,?_⟩
  · apply (vertexLabel hN hr hL).symm.injective
    simpa [hubLabel] using hja
  · apply (vertexLabel hN hr hL).symm.injective
    simpa [firstLabel] using hia

variable (P : LocalProc) (w : Option Nat) (c : Coins (size L))

def trace (h : 1 < L) (τ : Nat) (i : Fin (r+1)) : Bits :=
  delivered (net hN hr hL ell) w (hubLabel hN hr hL i) (firstLabel hN hr hL h i)
    (localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c τ (hubLabel hN hr hL i))

theorem boundary_of_trace (A' B' : Graph N) (h : 1 < L) (τ : Nat)
    (he : ∀ u < τ, ∀ i, trace hN hr hL ell A B s P w c h u i =
      trace hN hr hL ell A' B' s P w c h u i) :
    BoundaryEq (P := P) (net := net hN hr hL ell)
      (x := init hN hr hL ell A B s) (y := init hN hr hL ell A' B' s) (w := w) (c := c)
      (netDep hN hr hL) τ := by
  intro u hu i hi j hj h0
  obtain ⟨a,rfl,rfl⟩ := boundary_labels hN hr hL ell h i j hi h0 hj
  exact he u hu a

theorem left_reply (B' : Graph N) (b d : Nat) (hd : d ≤ L)
    (htrace : BoundaryEq (P := P) (net := net hN hr hL ell)
      (x := init hN hr hL ell A B s) (y := init hN hr hL ell A B' s) (w := w) (c := c)
      (netDep hN hr hL) (b*L))
    (i : Fin (size L)) (hi : netDep hN hr hL i = 0)
    (hzone : netCol hN hr hL i+b*L+d < L*r) :
    localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c (b*L+d) i =
    localAt P (net hN hr hL ell) (init hN hr hL ell A B' s) w c (b*L+d) i := by
  apply known_in_block (netDep hN hr hL) (netCol hN hr hL) (L_pos hN hr hL)
    (net_dep_step hN hr hL ell) (fun i j he h1 h2 => (net_col_step hN hr hL ell i j he h1 h2).1)
    ?_ b d hd htrace i hi hzone
  intro j hj
  rcases hj with hj|hj
  · exact initial_centre_congr hN hr hL ell A B A B' s j hj
  · exact initial_left_congr hN hr hL ell A B B' s j (by omega)

theorem right_reply (A' : Graph N) (b d : Nat) (hd : d ≤ L)
    (htrace : BoundaryEq (P := P) (net := net hN hr hL ell)
      (x := init hN hr hL ell A B s) (y := init hN hr hL ell A' B s) (w := w) (c := c)
      (netDep hN hr hL) (b*L))
    (i : Fin (size L)) (hi : netDep hN hr hL i = 0)
    (hzone : netRightCol hN hr hL i+b*L+d < L*r) :
    localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c (b*L+d) i =
    localAt P (net hN hr hL ell) (init hN hr hL ell A' B s) w c (b*L+d) i := by
  apply known_in_block (netDep hN hr hL) (netRightCol hN hr hL) (L_pos hN hr hL)
    (net_dep_step hN hr hL ell) (fun i j he h1 h2 => (net_col_step hN hr hL ell i j he h1 h2).2)
    ?_ b d hd htrace i hi hzone
  intro j hj
  rcases hj with hj|hj
  · exact initial_centre_congr hN hr hL ell A B A' B s j hj
  · apply initial_right_congr hN hr hL ell A B A' s j
    unfold netRightCol at hj
    omega

end
end Reach250.Gadget
end

section

namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r)
  (ell : Fin N → Fin N) (A B : Graph N) (s : Fin N)
  (P : LocalProc) (w : Option Nat) (c : Coins (size L))

theorem owned_left_trace (B' : Graph N) (h : 1 < L) (b d : Nat) (hd : d ≤ L)
    (hr4 : 4 ≤ L*r) (hT : b*L+d ≤ L*r/4)
    (i : Fin (r+1)) (owner : i.val*L ≤ L*r/2)
    (past : ∀ u < b*L, ∀ j, trace hN hr hL ell A B s P w c h u j =
      trace hN hr hL ell A B' s P w c h u j) :
    trace hN hr hL ell A B s P w c h (b*L+d) i =
      trace hN hr hL ell A B' s P w c h (b*L+d) i := by
  have hb := boundary_of_trace hN hr hL ell A B s P w c A B' h (b*L) past
  have hreply := left_reply hN hr hL ell A B s P w c B' b d hd hb
    (hubLabel hN hr hL i) (hubDep hN hr hL i) (by rw [hubCol]; omega)
  unfold trace
  rw [hreply]

theorem owned_right_trace (A' : Graph N) (h : 1 < L) (b d : Nat) (hd : d ≤ L)
    (hr4 : 4 ≤ L*r) (hT : b*L+d ≤ L*r/4)
    (i : Fin (r+1)) (owner : L*r/2 < i.val*L)
    (past : ∀ u < b*L, ∀ j, trace hN hr hL ell A B s P w c h u j =
      trace hN hr hL ell A' B s P w c h u j) :
    trace hN hr hL ell A B s P w c h (b*L+d) i =
      trace hN hr hL ell A' B s P w c h (b*L+d) i := by
  have hb := boundary_of_trace hN hr hL ell A B s P w c A' B h (b*L) past
  have hreply := right_reply hN hr hL ell A B s P w c A' b d hd hb
    (hubLabel hN hr hL i) (hubDep hN hr hL i) (by unfold netRightCol; rw [hubCol]; omega)
  unfold trace
  rw [hreply]

theorem sink_selected (B' : Graph N) (h : 1 < L) (b : Nat)
    (hT : b*L < L*r)
    (past : ∀ u < b*L, ∀ j, trace hN hr hL ell A B s P w c h u j =
      trace hN hr hL ell A B' s P w c h u j) (t : Fin N) :
    (localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c (b*L) (dst hN hr hL t)).answer =
    (localAt P (net hN hr hL ell) (init hN hr hL ell A B' s) w c (b*L) (dst hN hr hL t)).answer := by
  have hb := boundary_of_trace hN hr hL ell A B s P w c A B' h (b*L) past
  have hreply := left_reply hN hr hL ell A B s P w c B' b 0 (Nat.zero_le L) hb
    (dst hN hr hL t) (by simp [netDep,dst,outLabel,onTrack,dep])
    (by simpa [netCol,dst,outLabel,onTrack,col,exit,endCol] using hT)
  simpa only [Nat.add_zero] using congrArg NodeReply.answer hreply

end
end Reach250.Gadget
end

section

namespace Reach250.Block
open AtlasA Reach285 Reach250.Gadget Reach250.Fixed
noncomputable section

abbrev Payload (L r W : Nat) := Fin L → Fin (r+1) → Fixed.Word W
abbrev LeftMsg (L r W : Nat) := Payload L r W × Bool
abbrev RightMsg (L r W : Nat) := Payload L r W

structure Experiment (R X Z : Type) (N L r W m : Nat) where
  hN : 1 ≤ N
  hr : 1 ≤ r
  hL : L = N*r
  long : 1 < L
  large : 4 ≤ L*r
  stop : m*L ≤ L*r/4
  layer : Fin N → Fin N
  leftGraph : X → Graph N
  rightGraph : Z → Graph N
  source : Fin N
  sink : Fin N
  target : Nat
  proc : LocalProc
  coins : R → Coins (size L)

namespace Experiment
variable {R X Z : Type} {N L r W m : Nat} (E : Experiment R X Z N L r W m)

def msg (seed : R) (x : X) (z : Z) (u : Nat) (j : Fin (r+1)) : Bits :=
  Gadget.trace E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z) E.source
    E.proc (some W) (E.coins seed) E.long u j

theorem msg_length (seed : R) (x : X) (z : Z) (u : Nat) (j : Fin (r+1)) :
    (E.msg seed x z u j).length ≤ W :=
  delivered_length _ _ _ _ _

def result (seed : R) (x : X) (z : Z) : Bool :=
  decide ((localAt E.proc (net E.hN E.hr E.hL E.layer)
    (init E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z) E.source)
    (some W) (E.coins seed) (m*L) (dst E.hN E.hr E.hL E.sink)).answer = some (bin E.target))

def leftIdeal (i : Nat) (seed : R) (x : X) (z : Z) : LeftMsg L r W :=
  (fun d j => if i < m ∧ j.val*L ≤ L*r/2 then encode W (E.msg seed x z (i*L+d.val) j)
    else fun _ => false,
   if i = m then E.result seed x z else false)

def rightIdeal (i : Nat) (seed : R) (x : X) (z : Z) : RightMsg L r W :=
  fun d j => if i < m ∧ L*r/2 < j.val*L then encode W (E.msg seed x z (i*L+d.val) j)
    else fun _ => false

include E in
theorem time_in_block {i : Nat} (hi : i < m) (d : Fin L) : i*L+d.val ≤ L*r/4 := by
  have h := Nat.mul_le_mul_right L (show i+1 ≤ m by omega)
  rw [Nat.add_mul,one_mul] at h
  have hs := E.stop
  omega

theorem past_of_history {i : Nat} {seed : R} {x x' : X} {z z' : Z} (hi : i ≤ m)
    (hh : ideal E.leftIdeal E.rightIdeal i seed x z = ideal E.leftIdeal E.rightIdeal i seed x' z') :
    ∀ u < i*L, ∀ j, E.msg seed x z u j = E.msg seed x' z' u j := by
  intro u hu j
  have hp : 0 < L := by have h := E.long; omega
  let q : Fin i := ⟨u/L, (Nat.div_lt_iff_lt_mul hp).mpr hu⟩
  let d : Fin L := ⟨u%L,Nat.mod_lt _ hp⟩
  have htime : q.val*L+d.val = u := by
    dsimp [q,d]
    rw [Nat.mul_comm (u/L) L,Nat.add_comm]
    exact Nat.mod_add_div u L
  have hqm : q.val < m := q.isLt.trans_le hi
  obtain ⟨ha,hb⟩ := ideal_old E.leftIdeal E.rightIdeal hh q
  by_cases ho : j.val*L ≤ L*r/2
  · have he := congrFun (congrFun (congrArg Prod.fst ha) d) j
    simp only [leftIdeal,if_pos (And.intro hqm ho)] at he
    rw [htime] at he
    exact encode_inj (E.msg_length ..) (E.msg_length ..) he
  · have he := congrFun (congrFun hb d) j
    have ho' : L*r/2 < j.val*L := by omega
    simp only [rightIdeal,if_pos (And.intro hqm ho')] at he
    rw [htime] at he
    exact encode_inj (E.msg_length ..) (E.msg_length ..) he

theorem left_unique (i : Nat) (seed : R) (x : X) (z z' : Z)
    (hh : ideal E.leftIdeal E.rightIdeal i seed x z = ideal E.leftIdeal E.rightIdeal i seed x z') :
    E.leftIdeal i seed x z = E.leftIdeal i seed x z' := by
  apply Prod.ext
  · funext d j
    by_cases h : i < m ∧ j.val*L ≤ L*r/2
    · simp only [leftIdeal,if_pos h]
      apply congrArg (encode W)
      exact owned_left_trace E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z)
        E.source E.proc (some W) (E.coins seed) (E.rightGraph z') E.long i d.val
        (Nat.le_of_lt d.isLt) E.large (E.time_in_block h.1 d) j h.2
        (E.past_of_history (Nat.le_of_lt h.1) hh)
    · simp [leftIdeal,h]
  · by_cases he : i = m
    · subst i
      simp only [leftIdeal,if_pos rfl,result]
      have hstop : m*L < L*r := by have h := E.stop; have h' := E.large; omega
      rw [sink_selected E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z)
        E.source E.proc (some W) (E.coins seed) (E.rightGraph z') E.long m hstop
        (E.past_of_history le_rfl hh) E.sink]
    · simp [leftIdeal,he]

theorem right_unique (i : Nat) (seed : R) (x x' : X) (z : Z)
    (hh : ideal E.leftIdeal E.rightIdeal i seed x z = ideal E.leftIdeal E.rightIdeal i seed x' z) :
    E.rightIdeal i seed x z = E.rightIdeal i seed x' z := by
  funext d j
  by_cases h : i < m ∧ L*r/2 < j.val*L
  · simp only [rightIdeal,if_pos h]
    apply congrArg (encode W)
    exact owned_right_trace E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z)
      E.source E.proc (some W) (E.coins seed) (E.leftGraph x') E.long i d.val
      (Nat.le_of_lt d.isLt) E.large (E.time_in_block h.1 d) j h.2
      (E.past_of_history (Nat.le_of_lt h.1) hh)
  · simp [rightIdeal,h]

def play : Rounds R X Z Unit Unit (LeftMsg L r W) (RightMsg L r W) :=
  Fixed.protocol E.leftIdeal E.rightIdeal

theorem play_trace (i : Nat) (seed : R) (x : X) (z : Z) :
    E.play.trace i seed x z = ideal E.leftIdeal E.rightIdeal i seed x z :=
  protocol_trace _ _ E.left_unique E.right_unique i seed x z

def answer {i : Nat} (hm : m < i) (p : Hist (LeftMsg L r W) (RightMsg L r W) i) : Bool :=
  (p.2 ⟨m,hm⟩).2.1.2

theorem answer_play {i : Nat} (hm : m < i) (seed : R) (x : X) (z : Z) :
    answer hm (E.play.trace i seed x z) = E.result seed x z := by
  rw [E.play_trace]
  simp [answer,ideal,leftIdeal]

end Experiment

def width (L r W : Nat) : Nat := (W+1)*(r+1)*L

theorem payload_width (L r W : Nat) : Fits (Payload L r W) (width L r W) :=
  ((word_width W).array (r+1)).array L

theorem history_width (L r W i : Nat) :
    Fits (Hist (LeftMsg L r W) (RightMsg L r W) i) ((2*width L r W+1)*i) := by
  have hu : Fits Unit 0 := by simp [Fits]
  have hb : Fits Bool 1 := by simp [Fits]
  have ha : Fits (LeftMsg L r W) (width L r W+1) := (payload_width ..).pair hb
  classical
  have hc : Fits (Unit × LeftMsg L r W × RightMsg L r W) (0+((width L r W+1)+width L r W)) :=
    hu.pair (ha.pair (payload_width L r W))
  have hh : Fits (Fin i → Unit × LeftMsg L r W × RightMsg L r W) ((0+((width L r W+1)+width L r W))*i) :=
    hc.array i
  have hf := hu.pair hh
  convert hf using 1 <;> ring

end
end Reach250.Block
end

section

namespace Reach250
open AtlasA

abbrev Table (n T q : Nat) := Fin (T+1) → Fin n → Fin q → Bool

variable {n T q r : Nat}

def extend (b : Table n T q) : Coins n :=
  fun t i j => if h : t<T+1 ∧ j<q then b ⟨t,h.1⟩ i ⟨j,h.2⟩ else false

def cut (T q : Nat) (c : Coins n) : Table n T q := fun t i j => c t.val i j.val

def splitTable (n T q r : Nat) : Table n T (q+r) ≃ Table n T q × Table n T r where
  toFun b := (fun t i j => b t i (Fin.castAdd r j), fun t i j => b t i (Fin.natAdd q j))
  invFun bc := fun t i => Fin.append (bc.1 t i) (bc.2 t i)
  left_inv b := by
    funext t i j
    refine Fin.addCases ?_ ?_ j
    · intro k
      exact Fin.append_left _ _ k
    · intro k
      exact Fin.append_right _ _ k
  right_inv bc := by
    apply Prod.ext
    · funext t i j
      exact Fin.append_left _ _ j
    · funext t i j
      exact Fin.append_right _ _ j

theorem cut_extend (b : Table n T (q+r)) :
    cut T q (extend b) = (splitTable n T q r b).1 := by
  funext t i j
  unfold cut extend
  rw [dif_pos ⟨t.isLt, by omega⟩]
  rfl

def CountBound (T q : Nat) (E : Coins n → Prop) (p : ℚ) : Prop :=
  p * (Nat.card (Table n T q) : ℚ) ≤
    (Nat.card {b : Table n T q // E (extend b)} : ℚ)

theorem countBound_add {E : Coins n → Prop} {p : ℚ}
    (stable : ∀ c, E c ↔ E (extend (cut T q c)))
    (bound : CountBound T q E p) (r : Nat) : CountBound T (q+r) E p := by
  let parts := splitTable n T q r
  have he (b : Table n T (q+r)) : E (extend b) ↔ E (extend (parts b).1) := by
    rw [stable (extend b), cut_extend]
  let good : {b : Table n T (q+r) // E (extend b)} ≃
      {a : Table n T q // E (extend a)} × Table n T r :=
    { toFun := fun b => (⟨(parts b.val).1, (he b.val).mp b.property⟩, (parts b.val).2)
      invFun := fun a => ⟨parts.symm (a.1.val, a.2), (he _).mpr (by
        rw [parts.apply_symm_apply]
        exact a.1.property)⟩
      left_inv := by
        intro b
        apply Subtype.ext
        exact parts.symm_apply_apply b.val
      right_inv := by
        rintro ⟨⟨a, ha⟩, b⟩
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (parts.apply_symm_apply (a,b))
        · have hh := congrArg Prod.snd (parts.apply_symm_apply (a,b))
          exact hh }
  unfold CountBound at bound ⊢
  rw [Nat.card_congr parts, Nat.card_congr good, Nat.card_prod, Nat.card_prod,
      Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)

theorem probable_eventually {E : Coins n → Prop} {p : ℚ} (h : probable T E p) :
    ∃ q, ∀ Q ≥ q, CountBound T Q E p := by
  obtain ⟨q, stable, bound⟩ := h
  refine ⟨q, ?_⟩
  intro Q hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact countBound_add stable bound r

theorem common_public_table {ι : Type} [Finite ι] {E : ι → Coins n → Prop}
    {p : ℚ} (h : ∀ i, probable T (E i) p) :
    ∃ Q, ∀ i, CountBound T Q (E i) p := by
  classical
  choose q hq using fun i => probable_eventually (h i)
  obtain ⟨Q, hQ⟩ := (Set.finite_range q).bddAbove
  exact ⟨Q, fun i => hq i Q (hQ (Set.mem_range_self i))⟩

end Reach250
end

section

namespace Reach250
open AtlasA

theorem countBound_mono {n T Q : Nat} {E F : Coins n → Prop} {p p' : ℚ}
    (h : CountBound T Q E p) (hEF : ∀ c, E c → F c) (hp : p' ≤ p) :
    CountBound T Q F p' := by
  let f : {b : Table n T Q // E (extend b)} → {b : Table n T Q // F (extend b)} :=
    fun b => ⟨b.val, hEF _ b.property⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hh := congrArg Subtype.val hab
    exact Subtype.ext hh
  have hc := Nat.card_le_card_of_injective f inj
  unfold CountBound at h ⊢
  refine (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans (h.trans ?_)
  exact_mod_cast hc

theorem decision_on_finite_family {ι : Type} [Finite ι] {n T : Nat} (hn : 2 ≤ n)
    (A : LocalProc) (N : Net n) (init : ι → Fin n → Bits) (width : Option Nat)
    (w : ι → Fin n → Fin n → Nat) (s t : Fin n) (target d : Nat)
    (yes : ι → Prop)
    (dist : ∀ x, weightedDist N.g (w x) s t = target ↔ yes x)
    (runs : ∀ x, protocol A N (init x) width T (1-1/(n:ℚ)^3)
      (fun y => ∀ i, y i = bin (weightedDist N.g (w x) s i))) :
    ∃ Q, ∀ x, CountBound T Q
      (fun c => (localAt A N (init x) width c (T+d) t).answer = some (bin target) ↔ yes x)
      ((2:ℚ)/3) := by
  let E := fun x => byRound A N (init x) width T
    (fun y => ∀ i, y i = bin (weightedDist N.g (w x) s i))
  have h : ∀ x, probable T (E x) (1-1/(n:ℚ)^3) := fun x => (runs x).2
  obtain ⟨Q, hQ⟩ := common_public_table h
  refine ⟨Q, fun x => countBound_mono (hQ x) ?_ (success_bound hn)⟩
  intro c hc
  exact (read_decision (t := t) (byRound_pad hc d) target).trans (dist x)

end Reach250
end

section

namespace Reach250.Root
open AtlasA Reach285 Reach285.RecGraph Reach250.Scaling Reach250.Shared Reach250.Block
noncomputable section

variable (k : Nat) (hk : 12 ≤ k)

def rootInit (a : AliceRaw k) (b : BobRaw k) : Fin (n k) → Bits :=
  weightedInput (rootNet k (by omega)) Gadget.netId
    (rootWeight k (by omega) a b) [1,Gadget.netId (rootSSSPSource k (by omega))]

def rootTime (K c : Nat) : Nat :=
  K*(Nat.sqrt (n k)+diameter (rootNet k (by omega)).g)*logSize (n k)^c

def experiment (P : LocalProc) (W t Q : Nat) :
    Experiment (Table (n k) t Q) (AliceRaw k) (BobRaw k) (nRoot k)
      (L k) (r k) W (Scaling.blocks k) where
  hN := N_pos k
  hr := r_pos k
  hL := rfl
  long := by
    have h := Nat.le_mul_of_pos_left (r k) (N_pos k)
    have hr := r_ge_four k (by omega)
    change 1 < L k
    unfold L
    omega
  large := by
    have hl : r k ≤ L k := Nat.le_mul_of_pos_left _ (N_pos k)
    have h := Nat.le_mul_of_pos_right (L k) (r_pos k)
    have hr := r_ge_four k (by omega)
    omega
  stop := by
    have h := T_blocks k (by omega)
    unfold T H at h
    rw [Nat.mul_comm (Scaling.blocks k) (L k)]
    exact h.symm.le
  layer := rootLayer k (by omega)
  leftGraph := rootLeft k (by omega)
  rightGraph := rootRight k (by omega)
  source := rootSource k (by omega)
  sink := rootSink k (by omega)
  target := rootTarget k
  proc := P
  coins := extend

theorem root_table (P : LocalProc) (W t : Nat) (ht : t ≤ T k)
    (runs : ∀ a b, AtlasA.protocol P (rootNet k (by omega)) (rootInit k hk a b)
      (some W) t (1-1/(n k:ℚ)^3)
      (fun y => ∀ i, y i = bin (weightedDist (rootNet k (by omega)).g
        (rootWeight k (by omega) a b) (rootSSSPSource k (by omega)) i))) :
    ∃ Q, ∀ (z : Bool) (x : Support H0_pos candidates_pos (rootTree k) z),
      CountBound t Q
        (fun coins => ((localAt P (rootNet k (by omega)) (rootInit k hk x.val.2.1 x.val.2.2)
          (some W) coins (T k) (rootSSSPSink k (by omega))).answer =
          some (bin (rootTarget k)) ↔ z = true)) ((2:ℚ)/3) := by
  let w := fun x : AliceRaw k × BobRaw k => rootWeight k (by omega) x.1 x.2
  let yes := fun x : AliceRaw k × BobRaw k =>
    weightedDist (rootNet k (by omega)).g (w x) (rootSSSPSource k (by omega))
      (rootSSSPSink k (by omega)) = rootTarget k
  obtain ⟨Q,hQ⟩ := decision_on_finite_family (n_ge_two k) P (rootNet k (by omega))
    (fun x : AliceRaw k × BobRaw k => rootInit k hk x.1 x.2)
    (some W) w (rootSSSPSource k (by omega)) (rootSSSPSink k (by omega))
    (rootTarget k) (T k-t) yes (fun _ => Iff.rfl) (fun x => runs x.1 x.2)
  refine ⟨Q,fun z x => ?_⟩
  have h := hQ x.val.2
  rw [Nat.add_sub_of_le ht] at h
  apply countBound_mono h ?_ le_rfl
  intro coins hc
  exact hc.trans (rootSample_distance k (by omega) z x)

theorem experiment_result (P : LocalProc) (W t Q : Nat)
    (seed : Table (n k) t Q) (a : AliceRaw k) (b : BobRaw k) :
    (experiment k hk P W t Q).result seed a b = true ↔
      (localAt P (rootNet k (by omega)) (rootInit k hk a b)
        (some W) (extend seed) (T k) (rootSSSPSink k (by omega))).answer =
      some (bin (rootTarget k)) := by
  unfold Experiment.result
  simp only [decide_eq_true_eq]
  have hh : Scaling.blocks k*L k = T k := by rw [Nat.mul_comm,T_blocks k (by omega)]
  
  change (localAt P (rootNet k (by omega)) (rootInit k hk a b) (some W)
    (extend seed) (Scaling.blocks k*L k) (rootSSSPSink k (by omega))).answer =
      some (bin (rootTarget k)) ↔ _
  rw [hh]

end
end Reach250.Root
end

section

namespace Reach285.RecGraph
noncomputable section

def growth : ℝ := (2:ℝ)^3637

theorem cast_pow_two {v e : Nat} (h : v = 2^e) : (v:ℝ) = (2:ℝ)^e := by
  rw [h,Nat.cast_pow,Nat.cast_ofNat]

theorem growth_bound_nat : 512*F H0 ≤ candidates0*2^3637 := by
  have hF := mul_powers2 512 (F H0) 9 35876 (by decide) F0
  have ht := Nat.mul_le_mul_right (2^3637) candidates_bound
  have hpow := pow_two_mul 32248 3637
  
  exact hF.le.trans (hpow.ge.trans ht)

theorem growth_pos : 0 < growth := pow_pos (by norm_num) _

theorem count_cast_pos : 0 < (candidates0:ℝ) := Nat.cast_pos.mpr candidates_pos

theorem d_cast_pos : 0 < (d H0:ℝ) := Nat.cast_pos.mpr (pow_pos H0_pos _)

theorem F_cast_pos : 0 < (F H0:ℝ) := by
  rw [cast_pow_two F0]
  positivity

theorem growth_bound : 512*(F H0:ℝ)/(candidates0:ℝ) ≤ growth := by
  apply (div_le_iff₀ count_cast_pos).mpr
  have h := Nat.cast_le (α := ℝ).mpr growth_bound_nat
  push_cast at h
  change 512*(F H0:ℝ) ≤ growth*(candidates0:ℝ)
  unfold growth
  linarith [h]

theorem two_pow_mono {a b : Nat} (h : a ≤ b) : (2:ℝ)^a ≤ (2:ℝ)^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem two_pow_pos (a : Nat) : 0 < (2:ℝ)^a := pow_pos (by norm_num) _

def boundRatio (k q D : Nat) : ℝ :=
  (2:ℝ)^(8192*k+3637*q) / (2:ℝ)^(32768*min D k)

theorem boundRatio_succ (k q D : Nat) :
    boundRatio k (q+1) D = growth*boundRatio k q D := by
  have he : 8192*k+3637*(q+1) = 8192*k+3637*q+3637 := by omega
  unfold boundRatio growth
  rw [he,pow_add]
  ring

theorem boundRatio_advance (k q D : Nat) :
    growth/(d H0:ℝ)*boundRatio k q D ≤ boundRatio k (q+1) (D+1) := by
  rw [boundRatio_succ]
  unfold boundRatio
  have hm : 32768*min (D+1) k ≤ 32768*min D k+32768 := by omega
  have hp := two_pow_mono hm
  rw [pow_add] at hp
  have hd : (d H0:ℝ) = (2:ℝ)^32768 := cast_pow_two d0
  rw [← hd] at hp
  have h0 := two_pow_pos (32768*min D k)
  have h1 := two_pow_pos (32768*min (D+1) k)
  have h2 := two_pow_pos (8192*k+3637*q)
  have h := div_le_div_of_nonneg_left h2.le h1 hp
  rw [← div_div] at h
  calc
    growth / (d H0:ℝ) * ((2:ℝ)^(8192*k+3637*q)/(2:ℝ)^(32768*min D k)) =
        growth * (((2:ℝ)^(8192*k+3637*q)/(2:ℝ)^(32768*min D k))/(d H0:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h growth_pos.le

theorem Node.W_pos (s : Node) : 0 < (s.W:ℝ) :=
  Nat.cast_pos.mpr (Nat.pow_pos (by decide))

theorem GoodNode.W_lower_real {k : Nat} {s : Node} (g : GoodNode k s) :
    (2:ℝ)^(65536*k) ≤ (s.W:ℝ) := by exact_mod_cast g.W_lower

theorem GoodNode.left_exact_real {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    (s.left.W:ℝ)*(64*(d H0:ℝ)*(F H0:ℝ)) = (s.W:ℝ) := by
  exact_mod_cast g.left_exact hl

theorem GoodNode.right_exact_real {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    ((s.right k).W:ℝ)*(64*(F H0:ℝ)) = (s.W:ℝ) := by
  exact_mod_cast g.right_exact hl

def Ainfo (M : Nat → ℝ) (i : Nat) : ℝ :=
  M i / ((d H0:ℝ)*(candidates0:ℝ))

def Binfo (k : Nat) (s : Node) (M : Nat → ℝ) (i : Nat) : ℝ :=
  if i ≤ Schedule.cut s.clock then Ainfo M i
  else (2*M i+(shortWidth k:ℝ)+2)/(candidates0:ℝ)

theorem left_ratio {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) (M : Nat → ℝ) (i : Nat) :
    Ainfo M i/(s.left.W:ℝ) = (64*(F H0:ℝ)/(candidates0:ℝ))*(M i/(s.W:ℝ)) := by
  unfold Ainfo
  rw [← g.left_exact_real hl]
  have hd := d_cast_pos.ne'
  have ht := count_cast_pos.ne'
  have hf := F_cast_pos.ne'
  have hw := s.left.W_pos.ne'
  field_simp
  <;> ring

theorem right_ratio_early {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) (M : Nat → ℝ) (i : Nat)
    (hi : i ≤ Schedule.cut s.clock) :
    Binfo k s M i/((s.right k).W:ℝ) =
      (64*(F H0:ℝ)/((d H0:ℝ)*(candidates0:ℝ)))*(M i/(s.W:ℝ)) := by
  rw [Binfo,if_pos hi]
  unfold Ainfo
  rw [← g.right_exact_real hl]
  have hd := d_cast_pos.ne'
  have ht := count_cast_pos.ne'
  have hf := F_cast_pos.ne'
  have hw := (s.right k).W_pos.ne'
  field_simp
  <;> ring

theorem right_ratio_late {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) (M : Nat → ℝ) (i : Nat)
    (hi : Schedule.cut s.clock < i) :
    Binfo k s M i/((s.right k).W:ℝ) =
      (128*(F H0:ℝ)/(candidates0:ℝ))*(M i/(s.W:ℝ)) +
      ((shortWidth k:ℝ)+2)/((candidates0:ℝ)*((s.right k).W:ℝ)) := by
  rw [Binfo,if_neg (not_le.mpr hi),← g.right_exact_real hl]
  have ht := count_cast_pos.ne'
  have hf := F_cast_pos.ne'
  have hw := (s.right k).W_pos.ne'
  field_simp
  <;> ring

theorem nat_le_pow_two (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

theorem short_width_bound (k : Nat) (hk : 1 ≤ k) :
    shortWidth k+2 ≤ 2^(32768*k) := by
  have hp : k^2 ≤ (2^k)^2 := Nat.pow_le_pow_left (nat_le_pow_two k) 2
  have h1 : 1 ≤ (2:Nat)^(2*k) := Nat.one_le_pow _ _ (by decide)
  have h2 : k^2 ≤ (2:Nat)^(2*k) := by rwa [←pow_mul,Nat.mul_comm] at hp
  calc
    shortWidth k+2 ≤ 128*2^(2*k) := by unfold shortWidth; omega
    _ = 2^(7+2*k) := mul_powers2 128 _ 7 (2*k) (by decide) rfl
    _ ≤ 2^(32768*k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem additive_bound {k : Nat} {s : Node} (g : GoodNode k s)
    (hk : 1 ≤ k) (D : Nat) :
    ((shortWidth k:ℝ)+2)/((candidates0:ℝ)*(s.W:ℝ)) ≤
      boundRatio k s.q D/2 := by
  have h1 : (1:ℝ) ≤ (candidates0:ℝ) := by exact_mod_cast candidates_pos
  have hW := g.W_lower_real
  have hx : (shortWidth k:ℝ)+2 ≤ (2:ℝ)^(32768*k) := by exact_mod_cast short_width_bound k hk
  have hW' : (2:ℝ)^(65536*k) ≤ (candidates0:ℝ)*(s.W:ℝ) := by nlinarith [s.W_pos]
  have hden : 0 < (candidates0:ℝ)*(s.W:ℝ) := mul_pos count_cast_pos s.W_pos
  have h := div_le_div_of_nonneg_right hx hden.le
  have h' := div_le_div_of_nonneg_left (two_pow_pos (32768*k)).le (two_pow_pos (65536*k)) hW'
  have hpow : (2:ℝ)^(65536*k) = (2:ℝ)^(32768*k)*(2:ℝ)^(32768*k) := by
    rw [←pow_add]
    congr 1
    omega
  have hcancel : (2:ℝ)^(32768*k)/(2:ℝ)^(65536*k) = 1/(2:ℝ)^(32768*k) := by
    rw [hpow]
    have hp := (two_pow_pos (32768*k)).ne'
    field_simp
  have hb : (2:ℝ)^(32768*min D k) ≤ (2:ℝ)^(32768*k) :=
    two_pow_mono (by omega)
  have htop : (2:ℝ) ≤ (2:ℝ)^(8192*k+3637*s.q) := by
    simpa only [pow_one] using (two_pow_mono (a := 1) (b := 8192*k+3637*s.q) (by omega))
  calc
    _ ≤ (2:ℝ)^(32768*k)/(2:ℝ)^(65536*k) := h.trans h'
    _ = 1/(2:ℝ)^(32768*k) := hcancel
    _ ≤ 1/(2:ℝ)^(32768*min D k) :=
      div_le_div_of_nonneg_left (by norm_num) (two_pow_pos _) hb
    _ ≤ boundRatio k s.q D/2 := by
      unfold boundRatio
      have hL := div_le_div_of_nonneg_right htop (two_pow_pos (32768*min D k)).le
      rw [show (2:ℝ)/(2:ℝ)^(32768*min D k) = 2*(1/(2:ℝ)^(32768*min D k)) by ring] at hL
      linarith

def PrefixOK (k : Nat) (s : Node) (M : Nat → ℝ) : Prop :=
  M 0 = 0 ∧ ∀ i, 0 < i → i ≤ s.clock.r →
    0 ≤ M i ∧ M i/(s.W:ℝ) ≤ boundRatio k s.q (s.clock.D i)

def rootInfo (k i : Nat) : ℝ :=
  if i = 0 then 0 else ((nRoot k:Nat):ℝ)*(2:ℝ)^(8192*k)

theorem root_info_ok (k : Nat) : PrefixOK k (Node.root k) (rootInfo k) := by
  refine ⟨by simp [rootInfo],?_⟩
  intro i hi hir
  have hne := Nat.ne_of_gt hi
  have hw := (Node.root k).W_pos.ne'
  have he : (nRoot k:ℝ) = ((Node.root k).W:ℝ) := rfl
  rw [rootInfo,if_neg hne,he]
  constructor
  · positivity
  · change ((Node.root k).W:ℝ)*(2:ℝ)^(8192*k)/((Node.root k).W:ℝ) ≤
      boundRatio k 0 0
    simp only [boundRatio,Nat.mul_zero,Nat.add_zero,Nat.zero_min,pow_zero,div_one]
    field_simp
    exact le_rfl

theorem prefix_left {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    PrefixOK k s.left (Ainfo M) := by
  refine ⟨by unfold Ainfo; rw [h.1,zero_div],?_⟩
  intro i hi hir
  have hir' : i ≤ s.clock.r := hir.trans ((Schedule.cut_le s.clock).trans (Nat.sub_le _ _))
  have hM := h.2 i hi hir'
  have hnon := div_nonneg hM.1 (mul_pos d_cast_pos count_cast_pos).le
  refine ⟨hnon,?_⟩
  change Ainfo M i/(s.left.W:ℝ) ≤ boundRatio k (s.q+1) (s.clock.D i)
  rw [left_ratio g hl,boundRatio_succ]
  have hr : 0 ≤ M i/(s.W:ℝ) := div_nonneg hM.1 s.W_pos.le
  have hF : 0 ≤ 64*(F H0:ℝ)/candidates0 :=
    div_nonneg (mul_nonneg (by norm_num) F_cast_pos.le) count_cast_pos.le
  have hg : 64*(F H0:ℝ)/candidates0 ≤ growth := by
    have h := growth_bound
    have ht := count_cast_pos.ne'
    rw [show (512*(F H0:ℝ)/candidates0) = 8*(64*(F H0:ℝ)/candidates0) by ring] at h
    linarith
  exact (mul_le_mul_of_nonneg_right hg hr).trans (mul_le_mul_of_nonneg_left hM.2 growth_pos.le)

theorem prefix_right {k : Nat} {s : Node} (hk : 1 ≤ k) (g : GoodNode k s)
    (hl : Schedule.live k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    PrefixOK k (s.right k) (Binfo k s M) := by
  refine ⟨by rw [Binfo,if_pos (Nat.zero_le _)]; unfold Ainfo; rw [h.1,zero_div],?_⟩
  intro i hi hir
  have hM := h.2 i hi hir
  have hr : 0 ≤ M i/(s.W:ℝ) := div_nonneg hM.1 s.W_pos.le
  have hF : 0 ≤ 64*(F H0:ℝ)/candidates0 :=
    div_nonneg (mul_nonneg (by norm_num) F_cast_pos.le) count_cast_pos.le
  have hg : 8*(64*(F H0:ℝ)/candidates0) ≤ growth := by
    have h := growth_bound
    rwa [show (512*(F H0:ℝ)/candidates0) = 8*(64*(F H0:ℝ)/candidates0) by ring] at h
  by_cases hic : i ≤ Schedule.cut s.clock
  · refine ⟨by rw [Binfo,if_pos hic]; exact div_nonneg hM.1 (mul_pos d_cast_pos count_cast_pos).le,?_⟩
    rw [right_ratio_early g hl _ _ hic]
    change _ ≤ boundRatio k (s.q+1) (Schedule.advance s.clock.D (Schedule.cut s.clock) i)
    rw [Schedule.advance,if_pos hic]
    have hcoef : 64*(F H0:ℝ)/((d H0:ℝ)*(candidates0:ℝ)) ≤ growth/(d H0:ℝ) := by
      rw [show 64*(F H0:ℝ)/((d H0:ℝ)*(candidates0:ℝ)) = (64*(F H0:ℝ)/candidates0)/(d H0:ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith : 64*(F H0:ℝ)/candidates0 ≤ growth) d_cast_pos.le
    exact ((mul_le_mul_of_nonneg_right hcoef hr).trans
      (mul_le_mul_of_nonneg_left hM.2 (div_nonneg growth_pos.le d_cast_pos.le))).trans (boundRatio_advance _ _ _)
  · refine ⟨?_,?_⟩
    · rw [Binfo,if_neg hic]
      have hwn : 0 ≤ (shortWidth k:ℝ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith [hM.1]) count_cast_pos.le
    rw [right_ratio_late g hl _ _ (by omega)]
    change _ ≤ boundRatio k (s.q+1) (Schedule.advance s.clock.D (Schedule.cut s.clock) i)
    rw [Schedule.advance,if_neg hic]
    have hcoef : 128*(F H0:ℝ)/candidates0 ≤ growth/2 := by
      rw [show 128*(F H0:ℝ)/candidates0 = 2*(64*(F H0:ℝ)/candidates0) by ring]
      linarith
    have hh := (mul_le_mul_of_nonneg_right hcoef hr).trans
      (mul_le_mul_of_nonneg_left hM.2 (div_nonneg growth_pos.le (by norm_num) : 0 ≤ growth/2))
    have ha := additive_bound (g.right_good hl) hk (s.clock.D i)
    change _ ≤ boundRatio k (s.q+1) (s.clock.D i)/2 at ha
    rw [boundRatio_succ] at ha ⊢
    rw [show growth/2*boundRatio k s.q (s.clock.D i) = growth*boundRatio k s.q (s.clock.D i)/2 by ring] at hh
    linarith

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section

theorem boundRatio_upper (k q D : Nat) (h : q ≤ 4*k) :
    boundRatio k q D ≤ (2:ℝ)^(24576*k) := by
  have hd : (1:ℝ) ≤ (2:ℝ)^(32768*min D k) := one_le_pow₀ (by norm_num)
  unfold boundRatio
  have hN := two_pow_pos (8192*k+3637*q)
  have hq : (2:ℝ)^(8192*k+3637*q) ≤ (2:ℝ)^(24576*k) := two_pow_mono (by omega)
  calc
    _ ≤ (2:ℝ)^(8192*k+3637*q)/1 := div_le_div_of_nonneg_left hN.le (by norm_num) hd
    _ ≤ _ := by rwa [div_one]

theorem boundRatio_stopped (k q D : Nat) (h : q ≤ 4*k) (hD : k ≤ D) :
    boundRatio k q D ≤ 1/(2:ℝ)^(8192*k) := by
  unfold boundRatio
  rw [Nat.min_eq_right hD]
  have hp := two_pow_pos (32768*k)
  have hp' := two_pow_pos (8192*k)
  have hn : (2:ℝ)^(8192*k+3637*q) ≤ (2:ℝ)^(24576*k) := two_pow_mono (by omega)
  have he : (2:ℝ)^(32768*k) = (2:ℝ)^(24576*k)*(2:ℝ)^(8192*k) := by
    rw [←pow_add]
    congr 1
    omega
  calc
    _ ≤ (2:ℝ)^(24576*k)/(2:ℝ)^(32768*k) := div_le_div_of_nonneg_right hn hp.le
    _ = 1/(2:ℝ)^(8192*k) := by
      rw [he]
      have h0 := (two_pow_pos (24576*k)).ne'
      field_simp

theorem last_before_bound {k : Nat} {s : Node} (g : GoodNode k s)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    0 ≤ M (s.clock.r-1) ∧ M (s.clock.r-1)/(s.W:ℝ) ≤ 1/(2:ℝ)^(8192*k) := by
  by_cases hi : s.clock.r-1 = 0
  · rw [hi,h.1,zero_div]
    exact ⟨le_rfl,div_nonneg (by norm_num) (two_pow_pos _).le⟩
  · have hpre := h.2 (s.clock.r-1) (by omega) (Nat.sub_le _ _)
    have hD : k ≤ s.clock.D (s.clock.r-1) := hs.resolve_left (by intro he; rw [he] at hi; exact hi rfl)
    exact ⟨hpre.1,hpre.2.trans (boundRatio_stopped _ _ _ g.depth hD)⟩

theorem last_round_bound {k : Nat} {s : Node} (g : GoodNode k s) {M : Nat → ℝ}
    (h : PrefixOK k s M) :
    0 ≤ M s.clock.r ∧ M s.clock.r/(s.W:ℝ) ≤ (2:ℝ)^(24576*k) := by
  have hM := h.2 _ g.valid.1 le_rfl
  exact ⟨hM.1,hM.2.trans (boundRatio_upper _ _ _ g.depth)⟩

theorem width_poly (k : Nat) (hk : 1 ≤ k) : 4*k*shortWidth k ≤ 2^(32768*k) := by
  have hkpow := nat_le_pow_two k
  have h2 : k^2 ≤ (2:Nat)^(2*k) := by
    have h := Nat.pow_le_pow_left hkpow 2
    rwa [←pow_mul,Nat.mul_comm] at h
  have hpos : 1 ≤ (2:Nat)^(2*k) := Nat.one_le_pow _ _ (by decide)
  have hW : shortWidth k ≤ 128*2^(2*k) := by unfold shortWidth; omega
  have h4 : 4*k ≤ 4*2^k := Nat.mul_le_mul_left _ hkpow
  calc
    4*k*shortWidth k ≤ (4*2^k)*(128*2^(2*k)) := Nat.mul_le_mul h4 hW
    _ = 512*2^k*2^(2*k) := by ring
    _ = 2^(9+k+2*k) := mul_powers3 512 _ _ 9 k (2*k) (by decide) rfl rfl
    _ ≤ 2^(32768*k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem prelude_bound {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    (s.u:ℝ)/(s.W:ℝ) ≤ 1/(2:ℝ)^(8192*k) := by
  have hu : s.u ≤ 2^(32768*k) := g.width.trans
    ((Nat.mul_le_mul_right _ g.depth).trans (width_poly k hk))
  have hu' : (s.u:ℝ) ≤ (2:ℝ)^(32768*k) := by exact_mod_cast hu
  have hp := two_pow_pos (65536*k)
  have hq := two_pow_pos (32768*k)
  have he : (2:ℝ)^(65536*k) = (2:ℝ)^(32768*k)*(2:ℝ)^(32768*k) := by
    rw [←pow_add]
    congr 1
    omega
  calc
    _ ≤ (2:ℝ)^(32768*k)/(s.W:ℝ) := div_le_div_of_nonneg_right hu' s.W_pos.le
    _ ≤ (2:ℝ)^(32768*k)/(2:ℝ)^(65536*k) :=
      div_le_div_of_nonneg_left hq.le hp g.W_lower_real
    _ = 1/(2:ℝ)^(32768*k) := by rw [he]; field_simp [hq.ne']
    _ ≤ 1/(2:ℝ)^(8192*k) :=
      div_le_div_of_nonneg_left (by norm_num) (two_pow_pos _) (two_pow_mono (by omega))

theorem GoodNode.W_32 {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    32 ≤ s.W :=
  (show 32 ≤ (2:Nat)^5 from by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 5 ≤ 65536*k by omega)).trans g.W_lower)

theorem GoodNode.base_lower {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    (s.W:ℝ) ≤ 16*(s.base:ℝ) := by
  have hW := g.W_32 hk
  have h : s.W ≤ 16*s.base := by unfold Node.base; omega
  exact_mod_cast h

theorem GoodNode.base_pos {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    0 < (s.base:ℝ) := Nat.cast_pos.mpr (by have := g.base_ge hk; omega)

theorem leaf_prefix_ratio {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    (M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ) ≤ 32/(2:ℝ)^(8192*k) := by
  have hpre := last_before_bound g hs h
  have hu := prelude_bound g hk
  have hL : (M (s.clock.r-1)+(s.u:ℝ))/(s.W:ℝ) ≤ 2/(2:ℝ)^(8192*k) := by
    rw [add_div]
    exact (add_le_add hpre.2 hu).trans_eq (by ring)
  have hLn : 0 ≤ M (s.clock.r-1)+(s.u:ℝ) := add_nonneg hpre.1 (Nat.cast_nonneg _)
  have hW := g.base_lower hk
  have hb := g.base_pos hk
  have hdiv := div_le_div_of_nonneg_left hLn s.W_pos hW
  have hdiv' : (M (s.clock.r-1)+(s.u:ℝ))/(16*(s.base:ℝ)) ≤ _ := hdiv
  rw [show (M (s.clock.r-1)+(s.u:ℝ))/(16*(s.base:ℝ)) =
      ((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ))/16 by ring] at hdiv'
  calc
    _ = 16*(((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ))/16) := by ring
    _ ≤ 16*((M (s.clock.r-1)+(s.u:ℝ))/(s.W:ℝ)) := mul_le_mul_of_nonneg_left hdiv' (by norm_num)
    _ ≤ 16*(2/(2:ℝ)^(8192*k)) := mul_le_mul_of_nonneg_left hL (by norm_num)
    _ = _ := by ring

theorem leaf_last_ratio {k : Nat} {s : Node} (g : GoodNode k s)
    {M : Nat → ℝ} (h : PrefixOK k s M) :
    M s.clock.r ≤ ((s.W:ℝ)/(2:ℝ)^(20480*k))^2 := by
  have hlast := last_round_bound g h
  have hM := (div_le_iff₀ s.W_pos).mp hlast.2
  have hp := two_pow_pos (20480*k)
  have he : (2:ℝ)^(24576*k)*((2:ℝ)^(20480*k))^2 = (2:ℝ)^(65536*k) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have hm : (2:ℝ)^(24576*k) ≤ (s.W:ℝ)/((2:ℝ)^(20480*k))^2 := by
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    rw [he]
    exact g.W_lower_real
  calc
    _ ≤ (2:ℝ)^(24576*k)*(s.W:ℝ) := hM
    _ ≤ ((s.W:ℝ)/((2:ℝ)^(20480*k))^2)*(s.W:ℝ) :=
      mul_le_mul_of_nonneg_right hm s.W_pos.le
    _ = _ := by ring

def leafError (k : Nat) : ℝ := 780/(2:ℝ)^(4096*k)

theorem leaf_error_bound {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    30 * (Real.sqrt ((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ)) +
      Real.sqrt (M s.clock.r)/(s.base:ℝ) + 1/Real.sqrt (s.base:ℝ)) ≤ leafError k := by
  have hpre := leaf_prefix_ratio g hk hs h
  have hp := two_pow_pos (4096*k)
  have he : (2:ℝ)^(8192*k) = ((2:ℝ)^(4096*k))^2 := by
    rw [←pow_mul]
    congr 1
    omega
  have hpre' : Real.sqrt ((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ)) ≤ 6/(2:ℝ)^(4096*k) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (by norm_num) hp.le,?_⟩
    rw [he] at hpre
    exact hpre.trans (by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hsqrt : Real.sqrt (M s.clock.r) ≤ (s.W:ℝ)/(2:ℝ)^(20480*k) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg s.W_pos.le (two_pow_pos _).le,leaf_last_ratio g h⟩
  have hb := g.base_pos hk
  have hB := g.base_lower hk
  have hlast : Real.sqrt (M s.clock.r)/(s.base:ℝ) ≤ 16/(2:ℝ)^(4096*k) := by
    have h1 := div_le_div_of_nonneg_right hsqrt hb.le
    have h2 : ((s.W:ℝ)/(2:ℝ)^(20480*k))/(s.base:ℝ) ≤ 16/(2:ℝ)^(20480*k) := by
      calc
        _ = ((s.W:ℝ)/(s.base:ℝ))/(2:ℝ)^(20480*k) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hb).mpr hB) (two_pow_pos _).le
    exact (h1.trans h2).trans
      (div_le_div_of_nonneg_left (by norm_num) hp (two_pow_mono (by omega)))
  have hw : (2:ℝ)^(65536*k) ≤ 16*(s.base:ℝ) := g.W_lower_real.trans hB
  have hpowB : ((2:ℝ)^(32768*k))^2 = (2:ℝ)^(65536*k) := by
    rw [←pow_mul]
    congr 1
    omega
  have hpB := two_pow_pos (32768*k)
  have hB2 : ((2:ℝ)^(32768*k)/4)^2 ≤ s.base := by
    rw [div_pow,hpowB]
    apply (div_le_iff₀ (by norm_num : 0 < (4:ℝ)^2)).mpr
    nlinarith only [hw]
  have hS : (2:ℝ)^(32768*k)/4 ≤ Real.sqrt (s.base:ℝ) := by
    apply (Real.le_sqrt (by positivity) hb.le).mpr
    exact hB2
  have hthird : 1/Real.sqrt (s.base:ℝ) ≤ 4/(2:ℝ)^(4096*k) := by
    have h0 := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1:ℝ)) (div_pos hpB (by norm_num)) hS
    rw [one_div_div] at h0
    exact h0.trans (div_le_div_of_nonneg_left (by norm_num) hp (two_pow_mono (by omega)))
  unfold leafError
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hpre' hlast) hthird) (by norm_num)).trans_eq (by ring)

end
end Reach285.RecGraph
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace StateEmbedding

variable {ι Θ I J R X Z T : Type}
  [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype I] [Fintype J]
  [Fintype X] [Fintype Z]

def kernels (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (state : R → ι → Bool) :
    LocalKernels (Seed ι Θ R) I J X Z where
  f s a := mixture (prodMass (fun j => D.left (state s.2.2 j.1) (s.2.1 j)))
    (fun w => κ.f s.2.2 (merge s.1 a w))
  g s b := mixture (prodMass (fun j => D.right (state s.2.2 j.1) (s.2.1 j)))
    (fun w => κ.g s.2.2 (merge s.1 b w))
  f_law s _ := (prodLaw (fun j => D.left_law (state s.2.2 j.1) (s.2.1 j))).mix (fun _ => κ.f_law ..)
  g_law s _ := (prodLaw (fun j => D.right_law (state s.2.2 j.1) (s.2.1 j))).mix (fun _ => κ.g_law ..)

theorem run_inserted (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (state : R → ι → Bool)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (s : Seed ι Θ R) (a : I × J) (μ : ι → I × J → ℝ)
    (hrest : ∀ (j : {j : ι // j ≠ s.1}) (x : I × J),
      μ j.1 x = D.raw (state s.2.2 j.1) (s.2.1 j) x) :
    (kernels D κ state).run (fun s => p s.2.2) s a =
      insertedChannel μ (fun x => κ.run p s.2.2 (arrayEquiv ι I J x)) s.1 a := by
  funext y
  change rectLaw (mixture (prodMass (fun j => D.left (state s.2.2 j.1) (s.2.1 j)))
      (fun w => κ.f s.2.2 (merge s.1 a.1 w)))
    (mixture (prodMass (fun j => D.right (state s.2.2 j.1) (s.2.1 j)))
      (fun w => κ.g s.2.2 (merge s.1 a.2 w))) (p s.2.2) y = _
  rw [rectLaw_mix_product _ _ _ _ (hp s.2.2)]
  unfold insertedChannel
  rw [← Equiv.sum_comp (arrayEquiv {j : ι // j ≠ s.1} I J).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  change prodMass (fun j => D.left (state s.2.2 j.1) (s.2.1 j)) w *
    (prodMass (fun j => D.right (state s.2.2 j.1) (s.2.1 j)) v *
      rectLaw (κ.f s.2.2 (merge s.1 a.1 w)) (κ.g s.2.2 (merge s.1 a.2 v)) (p s.2.2) y) =
    restMass μ s.1 (fun j => (w j,v j)) *
      κ.run p s.2.2 (arrayEquiv ι I J (merge s.1 a (fun j => (w j,v j)))) y
  rw [merge_pairs]
  simp only [LocalKernels.run,restMass,hrest,InputFamily.raw,Finset.prod_mul_distrib,prodMass]
  ring

end StateEmbedding

namespace IsLaw
variable {A : Type} [Fintype A]

theorem type_nonempty {μ : A → ℝ} (h : IsLaw μ) : Nonempty A := by
  by_contra he
  have : IsEmpty A := not_nonempty_iff.mp he
  simpa using h.mass

end IsLaw

variable {A T : Type} [Fintype A] [Fintype T]

omit [Fintype T] in
theorem mixture_constant {μ : A → ℝ} (h : IsLaw μ) (q : T → ℝ) :
    mixture μ (fun _ => q) = q := by
  funext t
  simp only [mixture,← Finset.sum_mul,h.mass,one_mul]

theorem infoBits_constant {μ : A → ℝ} (h : IsLaw μ) (q : T → ℝ) :
    infoBits μ (fun _ => q) = 0 := by
  unfold infoBits
  rw [mixture_constant h]
  have hkl : klBits q q = 0 := by
    unfold klBits
    apply div_eq_zero_iff.mpr
    left
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : q t = 0 <;> simp [ht,div_self]
  simp [hkl]

end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap

namespace SelectorSwitch
variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

open SelectFamily

abbrev Extra (G H L U V R : Type) :=
  (G × H) × ((G × H → L) × (R × (G × H → U × V)))

abbrev Context (G H S L U V R : Type) :=
  (Latent G H S L × R) × (G × H → U × V)

abbrev SwitchSeed (G H S L U V R : Type) := Seed G S (Extra G H L U V R)

def extraLaw (B : InputFamily L U V) (ν : R → ℝ) (e : Extra G H L U V R) : ℝ :=
  (uniform G e.1.1 * uniform H e.1.2) *
  (prodMass (fun _ => B.latent) e.2.1 * (ν e.2.2.1 * prodMass (bZero B e.2.1) e.2.2.2))

theorem extraLaw_law (B : InputFamily L U V) (ν : R → ℝ) (hν : IsLaw ν)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) :
    IsLaw (extraLaw (G := G) (H := H) B ν) := by
  constructor
  · intro e
    exact mul_nonneg (mul_nonneg ((uniform_law hg).nonneg _) ((uniform_law hh).nonneg _))
      (mul_nonneg ((prodLaw (fun _ => B.latent_law)).nonneg _)
        (mul_nonneg (hν.nonneg _) ((prodLaw (fun k => B.raw_law false (e.2.1 k))).nonneg _)))
  · have hC (θ : G × H → L) : (∑ y, prodMass (bZero B θ) y) = 1 := (prodLaw (fun k => B.raw_law false (θ k))).mass
    have hL : (∑ θ : G × H → L, prodMass (fun _ => B.latent) θ) = 1 :=
      (prodLaw (fun _ => B.latent_law)).mass
    simp only [extraLaw,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,hC,mul_one,hν.mass,hL,
      (uniform_law hg).mass,(uniform_law hh).mass]

def arrange (G H S L U V R : Type) :
    (G × (G → S)) × Extra G H L U V R ≃ G × Context G H S L U V R where
  toFun t := (t.1.1,(( (t.2.1,(t.1.2,t.2.2.1)),t.2.2.2.1),t.2.2.2.2))
  invFun t := ((t.1,t.2.1.1.2.1),(t.2.1.1.1,(t.2.1.1.2.2,(t.2.1.2,t.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

def fullEquiv (G H S L U V R : Type) [DecidableEq G] :
    S × SwitchSeed G H S L U V R ≃ G × Context G H S L U V R :=
  (contextEquiv G S (Extra G H L U V R)).trans (arrange G H S L U V R)

def weight (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (t : Context G H S L U V R) : ℝ :=
  (family A B hg hh).context ν t.1 * prodMass (bZero B t.1.1.2.2) t.2

theorem weight_nonneg (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (hν : IsLaw ν) (t : Context G H S L U V R) :
    0 ≤ weight A B hg hh ν t :=
  mul_nonneg (((family A B hg hh).context_law hν).nonneg t.1)
    ((prodLaw (fun k => B.raw_law false (t.1.1.2.2 k))).nonneg t.2)

omit [Fintype R] in
theorem context_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (t : S × SwitchSeed G H S L U V R) :
    A.context (seedLaw A (extraLaw B ν)) t =
      uniform G (fullEquiv G H S L U V R t).1 * weight A B hg hh ν (fullEquiv G H S L U V R t).2 := by
  rcases t with ⟨s,⟨i,w,⟨⟨g,x⟩,l,r,C⟩⟩⟩
  change A.latent s * (uniform G i * (prodMass (fun _ => A.latent) w *
      ((uniform G g * uniform H x) * (prodMass (fun _ => B.latent) l *
        (ν r * prodMass (bZero B l) C))))) =
    uniform G i * (((uniform G g * uniform H x) *
      (prodMass (fun _ => A.latent) (merge i s w) * prodMass (fun _ => B.latent) l)) *
      ν r * prodMass (bZero B l) C)
  rw [prodMass_merge]
  unfold restMass prodMass
  ring

def stat (g i : G) (b : Bool) (j : G) : Bool :=
  if j = i then b else selector g j

def laws (A : InputFamily S I J) (g i : G) (θ : G → S) (b : Bool) (j : G) :=
  A.raw (stat g i b j) (θ j)

omit [Fintype G] in
theorem stat_false {g i : G} (h : i ≠ g) : stat g i false = selector g := by
  funext j
  by_cases hj : j = i
  · subst j; simp [stat,selector,h]
  · simp [stat,hj]

omit [Fintype G] in
theorem stat_true_swap (g i : G) : stat g i true = stat i g true := by
  funext j
  by_cases h : j = i <;> by_cases k : j = g <;> simp [stat,selector,h,k]

omit [Fintype G] in
theorem stat_true_self (g : G) : stat g g true = selector g := by
  funext j
  by_cases h : j = g <;> simp [stat,selector,h]

def selectMix (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (t : Context G H S L U V R) (s : G → Bool) : T → ℝ :=
  mixture (prodMass (fun j => A.raw (s j) (t.1.1.2.1 j)))
    (fun y => SelectFamily.channel κ p t.1 (t.2,y))

def fixedC (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z) :
    LocalKernels (Extra G H L U V R) (G → I) (G → J) X Z where
  f e a := κ.f e.2.2.1 (a,fun k => (e.2.2.2 k).1)
  g e b := κ.g e.2.2.1 (b,fun k => (e.2.2.2 k).2)
  f_law _e _a := κ.f_law .. 
  g_law _e _b := κ.g_law ..

def plainEmbed (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z) :
    LocalKernels (SwitchSeed G H S L U V R) I J X Z :=
  StateEmbedding.kernels A (fixedC κ) (fun e => selector e.1.1)

def embed (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (dummy : I × J) : LocalKernels (SwitchSeed G H S L U V R) I J X Z where
  f s a := (plainEmbed A κ).f s (if s.1 = s.2.2.1.1 then dummy.1 else a)
  g s b := (plainEmbed A κ).g s (if s.1 = s.2.2.1.1 then dummy.2 else b)
  f_law _s _a := (plainEmbed A κ).f_law .. 
  g_law _s _b := (plainEmbed A κ).g_law ..

def parentSeed (s : SwitchSeed G H S L U V R) : R := s.2.2.2.2.1

omit [Fintype H] [DecidableEq H] [Fintype L] [Fintype U] [Fintype V] [Fintype R] [Fintype T] in
theorem run_off (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (dummy : I × J) (t : S × SwitchSeed G H S L U V R)
    (h : t.2.1 ≠ t.2.2.2.1.1) (b : Bool) (a : I × J) :
    (embed A κ dummy).run (fun s => p (parentSeed s)) t.2 a =
      insertedChannel (laws A t.2.2.2.1.1 t.2.1 (merge t.2.1 t.1 t.2.2.1) b)
        (fun y => SelectFamily.channel κ p (fullEquiv G H S L U V R t).2.1
          ((fullEquiv G H S L U V R t).2.2,y)) t.2.1 a := by
  have he : (embed A κ dummy).run (fun s => p (parentSeed s)) t.2 a =
      (plainEmbed A κ).run (fun s => p (parentSeed s)) t.2 a := by
    simp only [LocalKernels.run,embed,if_neg h]
  rw [he]
  apply StateEmbedding.run_inserted A (fixedC κ) (fun e => selector e.1.1)
    (fun e => p e.2.2.1) (fun e => hp e.2.2.1) t.2 a
  intro j x
  unfold laws stat
  rw [if_neg j.2,merge_other]

omit [Fintype H] [DecidableEq H] [Fintype L] [Fintype U] [Fintype V] [Fintype R] [Fintype T] in
theorem run_diag (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (dummy : I × J) (s : SwitchSeed G H S L U V R)
    (h : s.1 = s.2.2.1.1) :
    (embed A κ dummy).run (fun s => p (parentSeed s)) s =
      fun _ => (plainEmbed A κ).run (fun s => p (parentSeed s)) s dummy := by
  funext a
  simp [LocalKernels.run,embed,h]

omit [Fintype G] [Fintype H] [DecidableEq H] [Fintype L] [Fintype U] [Fintype V] [Fintype R] in
theorem raw_at (A : InputFamily S I J) (g : G) (t : S × SwitchSeed G H S L U V R)
    (b : Bool) : A.raw b t.1 =
      laws A g t.2.1 (merge t.2.1 t.1 t.2.2.1) b t.2.1 := by
  simp [laws,stat,merge_self]

theorem info_at (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) (dummy : I × J)
    (t : S × SwitchSeed G H S L U V R) :
    let i := (fullEquiv G H S L U V R t).1
    let v := (fullEquiv G H S L U V R t).2
    infoBits (A.raw false t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2) =
      if i = v.1.1.1.1 then 0 else
        infoBits (aLaws A v.1.1.1.1 v.1.1.2.1 i)
          (insertedChannel (aLaws A v.1.1.1.1 v.1.1.2.1)
            (fun y => SelectFamily.channel κ p v.1 (v.2,y)) i) := by
  dsimp only
  change _ = if t.2.1 = t.2.2.2.1.1 then 0 else _
  by_cases h : t.2.1 = t.2.2.2.1.1
  · rw [if_pos h,run_diag A κ p dummy t.2 h]
    exact infoBits_constant (A.raw_law false t.1) _
  · rw [if_neg h]
    rw [funext (run_off A κ p hp dummy t h false)]
    rw [raw_at A t.2.2.2.1.1 t false]
    unfold laws
    rw [stat_false h]
    rfl

theorem tv_at (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) (dummy : I × J)
    (t : S × SwitchSeed G H S L U V R) :
    let i := (fullEquiv G H S L U V R t).1
    let v := (fullEquiv G H S L U V R t).2
    tv (mixture (A.raw false t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2))
      (mixture (A.raw true t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2)) =
      tv (selectMix A κ p v (selector v.1.1.1.1)) (selectMix A κ p v (stat v.1.1.1.1 i true)) := by
  dsimp only
  by_cases h : t.2.1 = t.2.2.2.1.1
  · rw [run_diag A κ p dummy t.2 h,mixture_constant (A.raw_law false t.1),
      mixture_constant (A.raw_law true t.1)]
    change tv _ _ = tv (selectMix A κ p _ (selector t.2.2.2.1.1))
      (selectMix A κ p _ (stat t.2.2.2.1.1 t.2.1 true))
    have hs : stat t.2.2.2.1.1 t.2.1 true = selector t.2.2.2.1.1 :=
      (congrArg (fun j => stat t.2.2.2.1.1 j true) h).trans (stat_true_self _)
    rw [hs]
    simp [tv]
  · have hm (b : Bool) :
        mixture (A.raw b t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2) =
          selectMix A κ p (fullEquiv G H S L U V R t).2 (stat t.2.2.2.1.1 t.2.1 b) := by
      rw [funext (run_off A κ p hp dummy t h b),raw_at A t.2.2.2.1.1 t b,inserted_mix]
      rfl
    rw [hm false,hm true,stat_false h]
    rfl

theorem budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (dummy : I × J) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν p ≤ M) :
    A.budget (embed A κ dummy) (seedLaw A (extraLaw B ν)) (fun s => p (parentSeed s)) ≤
      M / Fintype.card G := by
  classical
  let f := fun (q : G × Context G H S L U V R) =>
    uniform G q.1 * (weight A B hg hh ν q.2 *
      (if q.1 = q.2.1.1.1.1 then 0 else
        infoBits (aLaws A q.2.1.1.1.1 q.2.1.1.2.1 q.1)
          (insertedChannel (aLaws A q.2.1.1.1.1 q.2.1.1.2.1)
            (fun y => SelectFamily.channel κ p q.2.1 (q.2.2,y)) q.1)))
  unfold InputFamily.budget condInfoBits
  calc
    _ = ∑ t : S × SwitchSeed G H S L U V R, f (fullEquiv G H S L U V R t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [context_mass A B hg hh ν t,info_at A κ p hp dummy t]
      dsimp only [f]
      ring
    _ = ∑ q, f q := Equiv.sum_comp _ _
    _ = (∑ i : G, ∑ t : Context G H S L U V R, weight A B hg hh ν t *
        (if i = t.1.1.1.1 then 0 else
          infoBits (aLaws A t.1.1.1.1 t.1.1.2.1 i)
            (insertedChannel (aLaws A t.1.1.1.1 t.1.1.2.1)
              (fun y => SelectFamily.channel κ p t.1 (t.2,y)) i))) / Fintype.card G := by
      simp only [f,Fintype.sum_prod_type (α₁ := G) (α₂ := Context G H S L U V R),
        uniform,← Finset.mul_sum,one_div]
      ring
    _ ≤ _ := SelectFamily.selector_budget A B hg hh κ ν hν p hM

theorem tv_average (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (dummy : I × J) :
    tv (A.obs (embed A κ dummy) (seedLaw A (extraLaw B ν)) (fun s => p (parentSeed s)) false)
      (A.obs (embed A κ dummy) (seedLaw A (extraLaw B ν)) (fun s => p (parentSeed s)) true) =
    ∑ q : G × Context G H S L U V R, uniform G q.1 * weight A B hg hh ν q.2 *
      tv (selectMix A κ p q.2 (selector q.2.1.1.1.1))
        (selectMix A κ p q.2 (stat q.2.1.1.1.1 q.1 true)) := by
  rw [A.obs_tv _ _ (seedLaw_law A (extraLaw_law B ν hν hg hh) hg)]
  rw [← Equiv.sum_comp (fullEquiv G H S L U V R)]
  exact Finset.sum_congr rfl fun t _ => by
    rw [context_mass A B hg hh ν t,tv_at A κ p hp dummy t]

theorem first_leg (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E)
    (u c : Nat) (M : Nat → ℝ) (epsA : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hu : Fintype.card C ≤ 2^u)
    (hM : ∀ i ≤ c, (family A B hg hh).budget κ ν (π.trace i) ≤ M i) :
    (∑ q : G × Context G H S L U V R, uniform G q.1 * weight A B hg hh ν q.2 *
      tv (selectMix A κ (π.trace c) q.2 (selector q.2.1.1.1.1))
        (selectMix A κ (π.trace c) q.2 (stat q.2.1.1.1.1 q.1 true))) ≤ epsA := by
  let s₀ := Classical.choice A.latent_law.type_nonempty
  let dummy : I × J :=
    Classical.choice ((A.raw_law false s₀).type_nonempty)
  let ν' : SwitchSeed G H S L U V R → ℝ := seedLaw A (extraLaw B ν)
  let π' := π.seedMap (parentSeed (G := G) (H := H) (S := S) (L := L) (U := U) (V := V))
  have ht (i : Nat) : π'.trace i = fun s => π.trace i (parentSeed s) :=
    funext (π.seedMap_trace _ i)
  have hb (i : Nat) (hi : i ≤ c) : A.budget (embed A κ dummy) ν' (π'.trace i) ≤
      M i / Fintype.card G := by
    rw [ht]
    exact budget A B hg hh κ ν hν _ (π.prefix_rect i) dummy (hM i hi)
  have h := hA _ X Z P C D E ν' (embed A κ dummy) π'
    (seedLaw_law A (extraLaw_law B ν hν hg hh) hg) hu hb
  rw [ht,tv_average A B hg hh κ ν hν (π.trace c) (π.prefix_rect c) dummy] at h
  exact h

def exchange (G H S L U V R : Type) : G × Context G H S L U V R ≃ G × Context G H S L U V R where
  toFun q := (q.2.1.1.1.1,((((q.1,q.2.1.1.1.2),q.2.1.1.2),q.2.1.2),q.2.2))
  invFun q := (q.2.1.1.1.1,((((q.1,q.2.1.1.1.2),q.2.1.1.2),q.2.1.2),q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] in
theorem exchange_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (q : G × Context G H S L U V R) :
    uniform G (exchange G H S L U V R q).1 * weight A B hg hh ν (exchange G H S L U V R q).2 =
      uniform G q.1 * weight A B hg hh ν q.2 := rfl

theorem equation4 (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E)
    (u c : Nat) (M : Nat → ℝ) (epsA : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hu : Fintype.card C ≤ 2^u)
    (hM : ∀ i ≤ c, (family A B hg hh).budget κ ν (π.trace i) ≤ M i) :
    (∑ q : G × Context G H S L U V R, uniform G q.1 * weight A B hg hh ν q.2 *
      tv (selectMix A κ (π.trace c) q.2 (selector q.2.1.1.1.1))
        (selectMix A κ (π.trace c) q.2 (selector q.1))) ≤ 2 * epsA := by
  let f := fun q : G × Context G H S L U V R =>
    uniform G q.1 * weight A B hg hh ν q.2
  let g := fun q : G × Context G H S L U V R =>
    tv (selectMix A κ (π.trace c) q.2 (selector q.2.1.1.1.1))
      (selectMix A κ (π.trace c) q.2 (stat q.2.1.1.1.1 q.1 true))
  let h := fun q : G × Context G H S L U V R =>
    tv (selectMix A κ (π.trace c) q.2 (stat q.2.1.1.1.1 q.1 true))
      (selectMix A κ (π.trace c) q.2 (selector q.1))
  have ha : ∑ q, f q * g q ≤ epsA := first_leg A B hg hh κ ν hν π u c M epsA hA hu hM
  have hb : ∑ q, f q * h q ≤ epsA := by
    have he (q : G × Context G H S L U V R) : f (exchange G H S L U V R q) * g (exchange G H S L U V R q) =
        f q * h q := by
      rw [show f (exchange G H S L U V R q) = f q from exchange_mass A B hg hh ν q]
      apply congrArg (f q * ·)
      change tv (selectMix A κ (π.trace c) q.2 (selector q.1))
        (selectMix A κ (π.trace c) q.2 (stat q.1 q.2.1.1.1.1 true)) = _
      rw [stat_true_swap q.1 q.2.1.1.1.1,tv_symm]
    rw [← Equiv.sum_comp (exchange G H S L U V R)] at ha
    simp_rw [he] at ha
    exact ha
  calc
    _ ≤ ∑ q, f q * (g q + h q) := by
      refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (tv_triangle _ _ _) ?_
      exact mul_nonneg ((uniform_law hg).nonneg q.1) (weight_nonneg A B hg hh ν hν q.2)
    _ = (∑ q, f q * g q) + (∑ q, f q * h q) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ _ := by linarith

end SelectorSwitch

end
end Reach285
end

section

namespace Reach285
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {α β τ A B Z : Type*} {P : α → β → τ}

structure RectSplit (P : α → β → τ) where
  left : τ → α → Prop
  right : τ → β → Prop
  exactFiber : ∀ t x y, P x y = t ↔ left t x ∧ right t y

def Rectangular.splitOn (hP : Rectangular P) (f : A → α) (g : B → β) :
    RectSplit (fun x y => P (f x) (g y)) where
  left t x := leftOK P t (f x)
  right t y := rightOK P t (g y)
  exactFiber t x y := hP.fiber t (f x) (g y)

def Rectangular.split (hP : Rectangular P) : RectSplit P :=
  hP.splitOn id id

section Local
variable [Fintype α] {μ : α → ℝ}

def resample (μ : α → ℝ) (E : α → Prop) (x : α) : ℝ :=
  if massOn μ E = 0 then μ x else (if E x then μ x else 0) / massOn μ E

theorem resample_nonneg (hμ : ∀ x, 0 ≤ μ x) (E : α → Prop) (x : α) :
    0 ≤ resample μ E x := by
  rw [resample]
  split
  · exact hμ x
  · apply div_nonneg _ (massOn_nonneg hμ E)
    split
    · exact hμ x
    · exact le_rfl

theorem sum_resample (hμ : ∑ x, μ x = 1) (E : α → Prop) :
    ∑ x, resample μ E x = 1 := by
  by_cases h : massOn μ E = 0
  · simpa only [resample, if_pos h] using hμ
  · simp only [resample, if_neg h, ← Finset.sum_div]
    exact div_self h

theorem mass_mul_resample (hμ : ∀ x, 0 ≤ μ x) (E : α → Prop) (x : α) :
    massOn μ E * resample μ E x = if E x then μ x else 0 := by
  rw [resample]
  split
  · rename_i he
    have hn (i : α) (_ : i ∈ Finset.univ) : 0 ≤ (if E i then μ i else 0) := by
      split
      · exact hμ i
      · exact le_rfl
    have h : (if E x then μ x else 0) ≤ massOn μ E :=
      Finset.single_le_sum hn (Finset.mem_univ x)
    rw [he, zero_mul]
    exact le_antisymm (hn x (Finset.mem_univ x)) (h.trans_eq he)
  · rename_i he
    exact mul_div_cancel₀ _ he

end Local

namespace RectSplit
variable [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}

theorem factor (d : RectSplit P) (u : α → ℝ) (v : β → ℝ) (t : τ) :
    rectLaw u v P t = massOn u (d.left t) * massOn v (d.right t) :=
  rectLaw_of_iff u v _ _ (d.exactFiber t)

theorem posterior (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (t : τ) (x : α) (y : β) :
    rectLaw μ ν P t * (resample μ (d.left t) x * resample ν (d.right t) y) =
      if P x y = t then μ x * ν y else 0 := by
  rw [d.factor, mul_mul_mul_comm, mass_mul_resample hμ, mass_mul_resample hν]
  by_cases hx : d.left t x <;> by_cases hy : d.right t y <;>
    simp [d.exactFiber t x y, hx, hy]

theorem continuation (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (k : τ → α → β → Z) (t : τ) (z : Z) :
    rectLaw μ ν P t *
      rectLaw (resample μ (d.left t)) (resample ν (d.right t)) (k t) z =
      rectLaw μ ν (fun x y => (P x y, k (P x y) x y)) (t,z) := by
  conv_lhs => rhs; unfold rectLaw
  conv_rhs => unfold rectLaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : k t x y = z
  · rw [if_pos h, d.posterior hμ hν]
    by_cases he : P x y = t <;> simp [he,h]
  · by_cases he : P x y = t <;> simp [he,h]

theorem accepted_le (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    {a : τ → ℝ} (ha : ∀ t, a t ≤ rectLaw μ ν P t) (k : τ → α → β → Z) (t : τ) (z : Z) :
    a t * rectLaw (resample μ (d.left t)) (resample ν (d.right t)) (k t) z ≤
      rectLaw μ ν (fun x y => (P x y, k (P x y) x y)) (t,z) := by
  rw [← d.continuation hμ hν k t z]
  exact mul_le_mul_of_nonneg_right (ha t)
    (rectLaw_nonneg (resample_nonneg hμ _) (resample_nonneg hν _) _ _)

end RectSplit

def localRatio [Fintype α] (μ μ' : α → ℝ) (E : α → Prop) : ℝ :=
  massOn μ E / massOn μ' E

theorem localRatio_nonneg [Fintype α] {μ μ' : α → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hμ' : ∀ x, 0 ≤ μ' x) (E : α → Prop) :
    0 ≤ localRatio μ μ' E :=
  div_nonneg (massOn_nonneg hμ _) (massOn_nonneg hμ' _)

namespace RectSplit

def swap (d : RectSplit P) : RectSplit (fun y x => P x y) where
  left := d.right
  right := d.left
  exactFiber t y x := (d.exactFiber t x y).trans and_comm

variable [Fintype α] [Fintype β] {μ μ' : α → ℝ} {ν ν' : β → ℝ}

theorem change_left_le (d : RectSplit P) (μ' : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (t : τ) :
    rectLaw μ' ν P t * localRatio μ μ' (d.left t) ≤ rectLaw μ ν P t := by
  by_cases h : massOn μ' (d.left t) = 0
  · rw [localRatio, h, div_zero, mul_zero]
    exact rectLaw_nonneg hμ hν P t
  rw [d.factor, d.factor, localRatio, mul_right_comm, mul_div_cancel₀ _ h]

theorem expected_left_ratio_le [Fintype τ] (d : RectSplit P) (μ' : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (sμ : ∑ x, μ x = 1) (sν : ∑ y, ν y = 1) :
    ∑ t, rectLaw μ' ν P t * localRatio μ μ' (d.left t) ≤ 1 :=
  (Finset.sum_le_sum fun t _ => d.change_left_le μ' hμ hν t).trans_eq
    (rectLaw_normalized sμ sν P)

theorem expected_right_ratio_le [Fintype τ] (d : RectSplit P) (ν' : β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (sμ : ∑ x, μ x = 1) (sν : ∑ y, ν y = 1) :
    ∑ t, rectLaw μ ν' P t * localRatio ν ν' (d.right t) ≤ 1 := by
  rw [rectLaw_swap]
  exact d.swap.expected_left_ratio_le ν' hν hμ sν sμ

theorem overlap (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμ' : ∀ x, 0 ≤ μ' x) (hν' : ∀ y, 0 ≤ ν' y) (t : τ) :
    rectLaw μ' ν' P t * min 1 (localRatio μ μ' (d.left t) * localRatio ν ν' (d.right t)) =
      min (rectLaw μ ν P t) (rectLaw μ' ν' P t) := by
  by_cases h : rectLaw μ' ν' P t = 0
  · rw [h, zero_mul, min_eq_right (rectLaw_nonneg hμ hν P t)]
  rw [mul_min_of_nonneg _ _ (rectLaw_nonneg hμ' hν' P t), mul_one, min_comm]
  rw [d.factor] at h
  rw [d.factor, d.factor, localRatio, localRatio, div_mul_div_comm, mul_div_cancel₀ _ h]

end RectSplit

namespace Correction
open OutputGap

def inBand (η u : ℝ) : Prop := η^2 ≤ u ∧ u ≤ 1/η

theorem clip_loss {η u v a : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hl : inBand η u → inBand η v → min 1 (u*v) ≤ a + 2*η) :
    min 1 (u*v) ≤ a + 2*η + η*u + η*v := by
  have h₁ := mul_nonneg hη.le hu
  have h₂ := mul_nonneg hη.le hv
  have hm := min_le_left (1:ℝ) (u*v)
  have hn := min_le_right (1:ℝ) (u*v)
  by_cases h : u ≤ 1 / η
  · by_cases k : v ≤ 1 / η
    · have hx := (le_div_iff₀ hη).mp h
      have hy := (le_div_iff₀ hη).mp k
      by_cases hu' : η^2 ≤ u
      · by_cases hv' : η^2 ≤ v
        · linarith [hl ⟨hu', h⟩ ⟨hv', k⟩]
        have h₃ := mul_le_mul_of_nonneg_left (le_of_not_ge hv') hu
        have h₄ := mul_le_mul_of_nonneg_right hx hη.le
        linarith
      have h₃ := mul_le_mul_of_nonneg_right (le_of_not_ge hu') hv
      have h₄ := mul_le_mul_of_nonneg_right hy hη.le
      linarith
    · linarith [(div_lt_iff₀ hη).mp (lt_of_not_ge k)]
  · linarith [(div_lt_iff₀ hη).mp (lt_of_not_ge h)]

variable [Fintype τ] {p q u v a : τ → ℝ}

theorem sum_overlap (hp : ∑ t, p t = 1) (hq : ∑ t, q t = 1) :
    ∑ t, min (p t) (q t) = 1 - tv p q := by
  have he : ∀ t, min (p t) (q t) = (p t + q t - |p t - q t|) / 2 := by
    intro t
    rcases le_total (p t) (q t) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq, tv]
  ring

theorem accepted_mass {η : ℝ} (hη : 0 < η)
    (hp : ∑ t, p t = 1) (hq : ∑ t, q t = 1) (hq₀ : ∀ t, 0 ≤ q t)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) (ha : ∀ t, 0 ≤ a t)
    (su : ∑ t, q t * u t ≤ 1) (sv : ∑ t, q t * v t ≤ 1)
    (ho : ∀ t, q t * min 1 (u t*v t) = min (p t) (q t))
    (hl : ∀ t, inBand η (u t) → inBand η (v t) → min 1 (u t*v t) ≤ a t + 2*η) :
    1 - tv p q - 4*η ≤ ∑ t, q t * a t := by
  have hb (t : τ) : min (p t) (q t) ≤
      q t*a t + q t*(2*η) + q t*u t*η + q t*v t*η := by
    rw [← ho t]
    apply (mul_le_mul_of_nonneg_left (clip_loss hη (hu t) (hv t) (ha t) (hl t)) (hq₀ t)).trans_eq
    ring
  have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ => hb t
  rw [sum_overlap hp hq, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hq] at hs
  linarith [mul_le_mul_of_nonneg_right su hη.le, mul_le_mul_of_nonneg_right sv hη.le]

end Correction
end
end Reach285
end

section

namespace Reach285.Correction
noncomputable section
open OutputGap

abbrev Code (N : Nat) := Fin (N^3 + 1)

def encode (N : Nat) (u : ℝ) : Code N :=
  if h : u ≤ N then
    ⟨⌊u*(N:ℝ)^2⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      push_cast
      rw [show (N:ℝ)^3 = (N:ℝ)*(N:ℝ)^2 by ring]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)))⟩
  else 0

def decode {N : Nat} (i : Code N) : ℝ := (i.val : ℝ) / (N:ℝ)^2

def accept {N : Nat} (i j : Code N) : ℝ := min 1 (decode i * decode j)

theorem code_fits (m : Nat) : Fits (Code (2^m)) (3*m + 1) := by
  rw [Fits, Fintype.card_fin, ← pow_mul, Nat.mul_comm m 3, pow_succ]
  have h := Nat.two_pow_pos (3*m)
  omega

theorem correction_fits (m : Nat) : Fits (Code (2^m) × Code (2^m) × Bool) (8*m + 64) := by
  have h := (code_fits m).pair ((code_fits m).pair (show Fits Bool 1 by simp [Fits]))
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

variable {N : Nat} {u v : ℝ}

theorem decode_nonneg (i : Code N) : 0 ≤ decode i := by
  unfold decode
  positivity

theorem decode_le (hN : 0 < N) (hu : 0 ≤ u) : decode (encode N u) ≤ u := by
  rw [encode]
  split
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mpr
      (Nat.floor_le (mul_nonneg hu (sq_nonneg _)))
  · simpa [decode] using hu

theorem quant_error (hN : 0 < N) (hu : u ≤ N) :
    u - decode (encode N u) ≤ (1/(N:ℝ))^2 := by
  rw [encode, dif_pos hu, decode, div_pow, one_pow]
  apply sub_le_iff_le_add.mpr
  rw [← add_div]
  apply (le_div_iff₀ (by positivity : 0 < (N:ℝ)^2)).mpr
  rw [add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem accept_nonneg (i j : Code N) : 0 ≤ accept i j :=
  le_min zero_le_one (mul_nonneg (decode_nonneg i) (decode_nonneg j))

theorem accept_le (hN : 0 < N) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    accept (encode N u) (encode N v) ≤ min 1 (u*v) :=
  min_le_min le_rfl (mul_le_mul (decode_le hN hu) (decode_le hN hv) (decode_nonneg _) hu)

theorem accept_error (hN : 0 < N) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (bu : inBand (1/N) u) (bv : inBand (1/N) v) :
    min 1 (u*v) ≤ accept (encode N u) (encode N v) + 2*(1/N) := by
  have hu' : u ≤ N := by simpa using bu.2
  have hv' : v ≤ N := by simpa using bv.2
  have h₁ := mul_le_mul (quant_error hN hu') hv' hv (sq_nonneg _)
  have h₂ := mul_le_mul (quant_error hN hv') ((decode_le hN hu).trans hu')
    (decode_nonneg _) (sq_nonneg _)
  have h₃ : (1/(N:ℝ))^2 * N = 1/N := by field_simp
  have h₄ : 0 < 1/(N:ℝ) := by positivity
  unfold accept
  rcases le_total 1 (decode (encode N u) * decode (encode N v)) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left 1 (u*v)]
  · rw [min_eq_right h]
    linarith [min_le_right 1 (u*v)]

theorem accept_le_one (i j : Code N) : accept i j ≤ 1 := min_le_left _ _

variable {α β τ : Type} [Fintype α] [Fintype β] {P : α → β → τ}
  {μ μ' : α → ℝ} {ν ν' : β → ℝ}

def rate (d : RectSplit P) (N : Nat) (μ μ' : α → ℝ) (ν ν' : β → ℝ) (t : τ) : ℝ :=
  accept (encode N (localRatio μ μ' (d.left t))) (encode N (localRatio ν ν' (d.right t)))

theorem rate_le_overlap (d : RectSplit P) (hN : 0 < N)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') (t : τ) :
    rectLaw μ' ν' P t * rate d N μ μ' ν ν' t ≤ min (rectLaw μ ν P t) (rectLaw μ' ν' P t) := by
  rw [← d.overlap hμ.nonneg hν.nonneg hμ'.nonneg hν'.nonneg t]
  exact mul_le_mul_of_nonneg_left
    (accept_le hN (localRatio_nonneg hμ.nonneg hμ'.nonneg _)
      (localRatio_nonneg hν.nonneg hν'.nonneg _))
    (rectLaw_nonneg hμ'.nonneg hν'.nonneg _ _)

theorem grid_mass [Fintype τ] (d : RectSplit P) (hN : 0 < N)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') :
    1 - tv (rectLaw μ ν P) (rectLaw μ' ν' P) - 4*(1/N) ≤
      ∑ t, rectLaw μ' ν' P t * rate d N μ μ' ν ν' t := by
  have hu t := localRatio_nonneg hμ.nonneg hμ'.nonneg (d.left t)
  have hv t := localRatio_nonneg hν.nonneg hν'.nonneg (d.right t)
  exact accepted_mass (by positivity)
    (rectLaw_normalized hμ.mass hν.mass P) (rectLaw_normalized hμ'.mass hν'.mass P)
    (rectLaw_nonneg hμ'.nonneg hν'.nonneg P) hu hv (fun t => accept_nonneg _ _)
    (d.expected_left_ratio_le μ' hμ.nonneg hν'.nonneg hμ.mass hν'.mass)
    (d.expected_right_ratio_le ν' hμ'.nonneg hν.nonneg hμ'.mass hν.mass)
    (d.overlap hμ.nonneg hν.nonneg hμ'.nonneg hν'.nonneg)
    (fun t => accept_error hN (hu t) (hv t))

theorem grid_continuation {Z : Type*} (d : RectSplit P) (hN : 0 < N)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν')
    (k : τ → α → β → Z) (t : τ) (z : Z) :
    (rectLaw μ' ν' P t * rate d N μ μ' ν ν' t) *
      rectLaw (resample μ (d.left t)) (resample ν (d.right t)) (k t) z ≤
      rectLaw μ ν (fun x y => (P x y, k (P x y) x y)) (t,z) :=
  d.accepted_le hμ.nonneg hν.nonneg
    (a := fun r => rectLaw μ' ν' P r * rate d N μ μ' ν ν' r)
    (fun r => (rate_le_overlap d hN hμ hν hμ' hν' r).trans (min_le_left _ _)) k t z

end
end Reach285.Correction
end

section

namespace Reach285
noncomputable section
open Correction

namespace ChangeProtocol
variable {R X Z P C A B : Type}

abbrev Journal (N : Nat) := Code N × Code N × Bool
abbrev Left (N c : Nat) (P C A B X : Type) :=
  X × ((History P C A B c → Code N) × ((History P C A B c → X) × (Code N × Code N → Bool)))
abbrev Right (N c : Nat) (P C A B Z : Type) :=
  Z × ((History P C A B c → Code N) × (History P C A B c → Z))

def blank (N : Nat) : Journal N := (0,0,false)

def strip {N : Nat} {i : Nat} (t : History P (Journal N × C) A B i) :
    History P C A B i :=
  (t.1,fun j => ((t.2 j).1.2,(t.2 j).2))

def takePrefix {i : Nat} (c : Nat) (pad : C × A × B) (t : History P C A B i) :
    History P C A B c :=
  (t.1,fun j => if h : j.val < i then t.2 ⟨j.val,h⟩ else pad)

def liftHistory {N : Nat} {i : Nat} (c : Nat) (j : Journal N)
    (t : History P C A B i) : History P (Journal N × C) A B i :=
  (t.1,fun k => ((if k.val = c then j else blank N,(t.2 k).1),(t.2 k).2))

theorem strip_lift {N i : Nat} (c : Nat) (j : Journal N) (t : History P C A B i) :
    strip (liftHistory c j t) = t := rfl

theorem prefix_self {i : Nat} (pad : C × A × B) (t : History P C A B i) :
    takePrefix i pad t = t := by
  refine Prod.ext rfl ?_
  funext j
  simp [takePrefix]

theorem prefix_snoc {i c : Nat} (hc : c ≤ i) (pad : C × A × B)
    (t : History P C A B i) (m : C × A × B) :
    takePrefix c pad (t.1,Fin.snoc t.2 m) = takePrefix c pad t := by
  refine Prod.ext rfl ?_
  funext j
  have hi : j.val < i := lt_of_lt_of_le j.isLt hc
  simp only [takePrefix,dif_pos hi,dif_pos (Nat.lt_succ_of_lt hi)]
  exact Fin.snoc_castSucc (α := fun _ => C × A × B) m t.2 ⟨j.val,hi⟩

def journal {N c : Nat} (t : History P C A B c)
    (x : Left N c P C A B X) (z : Right N c P C A B Z) : Journal N :=
  (x.2.1 t,z.2.1 t,x.2.2.2 (x.2.1 t,z.2.1 t))

theorem journal_rect {N c : Nat} (t : History P C A B c) :
    Rectangular (journal (N := N) (X := X) (Z := Z) t) := by
  intro x z x' z' h
  have hr : z.2.1 t = z'.2.1 t := congrArg (fun q : Journal N => q.2.1) h
  unfold journal
  rw [← hr]

def kept {N i : Nat} (c : Nat) (t : History P (Journal N × C) A B i) : Journal N :=
  if h : c < i then (t.2 ⟨c,h⟩).1.1 else blank N

theorem kept_lift {N i : Nat} (c : Nat) (j : Journal N)
    (t : History P C A B i) (h : c < i) :
    kept c (liftHistory c j t) = j := by simp [kept,liftHistory,h]

def now {N c i : Nat} (pad : C × A × B)
    (t : History P (Journal N × C) A B i) (x : Left N c P C A B X)
    (z : Right N c P C A B Z) : Journal N :=
  if i = c then journal (takePrefix c pad (strip t)) x z else blank N

theorem now_rect {N c i : Nat} (pad : C × A × B)
    (t : History P (Journal N × C) A B i) :
    Rectangular (now (N := N) (c := c) (X := X) (Z := Z) pad t) := by
  unfold Rectangular now
  by_cases h : i = c
  · simp only [if_pos h]
    exact journal_rect (N := N) (X := X) (Z := Z) (takePrefix c pad (strip t))
  · simp only [if_neg h]
    intros; trivial

def allowed {N i : Nat} (c : Nat) (t : History P (Journal N × C) A B i) (j : Journal N) : Bool :=
  if i = c then j.2.2 else (kept c t).2.2

def shortAfter {N c : Nat} (π : Rounds R X Z P C A B) (pad : C × A × B)
    (i : Nat) (r : R) (t : History P (Journal N × C) A B i) (j : Journal N)
    (x : Left N c P C A B X) (z : Right N c P C A B Z) : C :=
  if i < c then π.short i r (strip t) x.1 z.1
  else if allowed c t j then
    π.short i r (strip t) (x.2.2.1 (takePrefix c pad (strip t))) (z.2.2 (takePrefix c pad (strip t)))
  else pad.1

theorem shortAfter_rect {N c : Nat} (π : Rounds R X Z P C A B) (pad : C × A × B)
    (i : Nat) (r : R) (t : History P (Journal N × C) A B i) (j : Journal N) :
    Rectangular (shortAfter (c := c) π pad i r t j) := by
  unfold Rectangular shortAfter
  by_cases h : i < c
  · simp only [if_pos h]
    exact (π.short_rect i r (strip t)).precomp
      (fun x : Left N c P C A B X => x.1) (fun z : Right N c P C A B Z => z.1)
  · cases ha : allowed c t j
    · simp only [if_neg h,Bool.false_eq_true,if_false]
      intros; trivial
    · simp only [if_neg h,if_true]
      exact (π.short_rect i r (strip t)).precomp
        (fun x : Left N c P C A B X => x.2.2.1 (takePrefix c pad (strip t)))
        (fun z : Right N c P C A B Z => z.2.2 (takePrefix c pad (strip t)))

def rounds (N c : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B) :
    Rounds R (Left N c P C A B X) (Right N c P C A B Z) P (Journal N × C) A B where
  pre r x z := π.pre r x.1 z.1
  short i r t := addRect (now pad t) (shortAfter π pad i r t)
  sendA i r t j x :=
    if i < c then π.sendA i r (strip t) j.2 x.1
    else if allowed c t j.1 then π.sendA i r (strip t) j.2 (x.2.2.1 (takePrefix c pad (strip t)))
    else pad.2.1
  sendB i r t j z :=
    if i < c then π.sendB i r (strip t) j.2 z.1
    else if allowed c t j.1 then π.sendB i r (strip t) j.2 (z.2.2 (takePrefix c pad (strip t)))
    else pad.2.2
  pre_rect r := (π.pre_rect r).precomp Prod.fst Prod.fst
  short_rect i r t := (now_rect pad t).addRect _ (shortAfter_rect π pad i r t)

theorem width {u m : Nat} [Fintype C] (hu : Fintype.card C ≤ 2^u) :
    Fintype.card (Journal (2^m) × C) ≤ 2^(u + (8*m+64)) := by
  have h := (correction_fits m).pair (show Fits C u from hu)
  simpa only [Fits, Nat.add_comm (8*m+64) u] using h

theorem lift_snoc {N i : Nat} (c : Nat) (j : Journal N) (t : History P C A B i)
    (m : C × A × B) :
    liftHistory c j (t.1,Fin.snoc t.2 m) =
      ((liftHistory c j t).1,Fin.snoc (liftHistory c j t).2
        ((if i = c then j else blank N,m.1),m.2)) := by
  refine Prod.ext rfl ?_
  funext k
  refine Fin.lastCases ?_ (fun a => ?_) k
  · simp [liftHistory]
  · simp [liftHistory]

theorem trace_early (N c : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B)
    (i : Nat) (hi : i ≤ c) (r : R) (x : Left N c P C A B X) (z : Right N c P C A B Z) :
    (rounds N c π pad).trace i r x z = liftHistory c (blank N) (π.trace i r x.1 z.1) := by
  induction i with
  | zero =>
    refine Prod.ext rfl ?_
    funext j
    exact Fin.elim0 j
  | succ i ih =>
    have hlt : i < c := by omega
    conv_lhs => rw [Rounds.trace]
    rw [ih (Nat.le_of_lt hlt)]
    conv_rhs => rw [Rounds.trace,lift_snoc]
    simp only [rounds,addRect,now,shortAfter,if_pos hlt,if_neg (Nat.ne_of_lt hlt),strip_lift]

def resume (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x : X) (z : Z) (d : Bool) {c : Nat} (t : History P C A B c) :
    (n : Nat) → History P C A B (c+n)
  | 0 => t
  | n+1 =>
    let old := resume π pad r x z d t n
    let msg := if d then
      let q := π.short (c+n) r old x z
      (q,π.sendA (c+n) r old q x,π.sendB (c+n) r old q z)
      else pad
    (old.1,Fin.snoc old.2 msg)

theorem resume_true (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x : X) (z : Z) (c n : Nat) :
    resume π pad r x z true (π.trace c r x z) n = π.trace (c+n) r x z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resume,if_true,ih,Rounds.trace]; rfl

theorem resume_prefix (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x : X) (z : Z) (d : Bool) {c : Nat} (t : History P C A B c) (n : Nat) :
    takePrefix c pad (resume π pad r x z d t n) = t := by
  induction n with
  | zero => exact prefix_self pad t
  | succ n ih =>
    rw [resume,prefix_snoc (by omega),ih]

theorem resume_false (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x x' : X) (z z' : Z) {c : Nat} (t : History P C A B c) (n : Nat) :
    resume π pad r x z false t n = resume π pad r x' z' false t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resume,Bool.false_eq_true,if_false,ih]

theorem trace_late (N c : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B)
    (n : Nat) (hn : 0 < n) (r : R) (x : Left N c P C A B X) (z : Right N c P C A B Z) :
    let t := π.trace c r x.1 z.1
    let j := journal t x z
    (rounds N c π pad).trace (c+n) r x z =
      liftHistory c j (resume π pad r (x.2.2.1 t) (z.2.2 t) j.2.2 t n) := by
  dsimp only
  let t := π.trace c r x.1 z.1
  let j := journal t x z
  let q := fun k => resume π pad r (x.2.2.1 t) (z.2.2 t) j.2.2 t k
  change _ = liftHistory c j (q n)
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      have he := trace_early N c π pad c le_rfl r x z
      change (rounds N c π pad).trace (c+1) r x z = _
      conv_lhs => rw [Rounds.trace]
      rw [he]
      simp only [rounds,addRect,now,shortAfter,allowed,
        lt_irrefl,if_false,strip_lift,prefix_self]
      change _ = liftHistory c j (q 1)
      unfold q
      rw [resume,lift_snoc]
      have hneq (k : Fin c) : k.val ≠ c := ne_of_lt k.isLt
      cases hj : (journal (π.trace c r x.1 z.1) x z).2.2 <;> simp [t,j,blank,liftHistory,resume,hneq,hj]
    · have hp : 0 < n := Nat.pos_of_ne_zero h
      have hlt : c < c+n := by omega
      have hne : c+n ≠ c := ne_of_gt hlt
      change (rounds N c π pad).trace ((c+n)+1) r x z = _
      conv_lhs => rw [Rounds.trace]
      rw [ih hp]
      simp only [rounds,addRect,now,shortAfter,allowed,
        if_neg hne,if_neg (Nat.not_lt_of_le (Nat.le_of_lt hlt)),strip_lift,
        kept_lift c j (q n) hlt]
      have hpre : takePrefix c pad (q n) = t := resume_prefix π pad _ _ _ _ _ n
      rw [hpre]
      unfold q
      rw [resume,lift_snoc]
      cases hj : j.2.2 <;> simp [h]

end ChangeProtocol
end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap
namespace SelectError

variable {Ω : Type} [Fintype Ω]

theorem event_gap {p q : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q) (E : Finset Ω) :
    ∑ x ∈ E, (p x - q x) ≤ tv p q := by
  rw [tv_positive_part hp hq]
  calc
    _ ≤ ∑ x ∈ E, max (p x - q x) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun _ _ _ => le_max_right _ _)

theorem accepted_event_gap {p q : Ω × Bool → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (E : Finset Ω) :
    ∑ x ∈ E, (p (x,true) - q (x,true)) ≤ tv p q := by
  let f : Ω ↪ Ω × Bool := ⟨fun x => (x,true),fun _ _ h => congrArg Prod.fst h⟩
  have h := event_gap hp hq (E.map f)
  rw [Finset.sum_map] at h
  exact h

theorem final_gap {P₀ P₁ : Ω → ℝ} {S₀ S₁ : Ω × Bool → ℝ}
    (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁) (hS₀ : IsLaw S₀) (hS₁ : IsLaw S₁)
    (hdom₀ : ∀ x, S₀ (x,true) ≤ P₀ x) (hdom₁ : ∀ x, S₁ (x,true) ≤ P₁ x)
    {δ eps : ℝ} (hρ : 1 - ∑ x, S₀ (x,true) ≤ δ)
    (heps : tv S₀ S₁ ≤ eps) :
    tv P₀ P₁ ≤ δ + eps := by
  classical
  let E := Finset.univ.filter fun x => P₁ x ≤ P₀ x
  have htv : tv P₀ P₁ = ∑ x ∈ E, (P₀ x - P₁ x) := by
    rw [tv_positive_part hP₀ hP₁]
    simp only [E,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : P₁ x ≤ P₀ x
    · simp [h]
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hloss : ∑ x ∈ E, (P₀ x - S₀ (x,true)) ≤ δ := by
    calc
      _ ≤ ∑ x, (P₀ x - S₀ (x,true)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun x _ _ => sub_nonneg.mpr (hdom₀ x))
      _ ≤ δ := by rw [Finset.sum_sub_distrib,hP₀.mass]; exact hρ
  have hacc := (accepted_event_gap hS₀ hS₁ E).trans heps
  rw [htv]
  calc
    _ ≤ ∑ x ∈ E, ((P₀ x - S₀ (x,true)) + (S₀ (x,true) - S₁ (x,true))) := by
      exact Finset.sum_le_sum fun x _ => by linarith [hdom₁ x]
    _ ≤ δ + eps := by rw [Finset.sum_add_distrib]; exact add_le_add hloss hacc

end SelectError
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace CorrectionLaw

variable {U V T Z J : Type} [Fintype U] [Fintype V] [Fintype T] [Fintype Z] [Fintype J]

def decision (a : ℝ) (d : Bool) := if d then a else 1-a

theorem decision_law {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : IsLaw (decision a) := by
  constructor
  · intro d; cases d <;> simp [decision,h₀,sub_nonneg.mpr h₁]
  · simp [decision]

variable [DecidableEq Z]

end CorrectionLaw
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap Correction

namespace ChangeSampling

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem table_expect (μ : ι → A → ℝ) (hμ : ∀ i, IsLaw (μ i))
    (i : ι) (f : A → ℝ) :
    ∑ w, prodMass μ w * f (w i) = ∑ a, μ i a * f a := by
  rw [split_expect μ i]
  simp only [merge_self,← Finset.sum_mul,(restMass_law hμ i).mass,one_mul]

variable {X Z T Y : Type} [Fintype X] [Fintype Z] [Fintype T] [Fintype Y] [DecidableEq T]

theorem resample_law {μ : A → ℝ} (h : IsLaw μ) (E : A → Prop) :
    IsLaw (resample μ E) := ⟨resample_nonneg h.nonneg E,sum_resample h.mass E⟩

def coinLaw (N : Nat) (p : Code N × Code N) : Bool → ℝ :=
  CorrectionLaw.decision (accept p.1 p.2)

theorem coinLaw_law (N : Nat) (p : Code N × Code N) : IsLaw (coinLaw N p) :=
  CorrectionLaw.decision_law (accept_nonneg _ _) (accept_le_one _ _)

abbrev LeftRaw (N : Nat) (T X : Type) := X × ((T → X) × (Code N × Code N → Bool))
abbrev RightRaw (T Z : Type) := Z × (T → Z)
abbrev LeftState (N : Nat) (T X : Type) :=
  X × ((T → Code N) × ((T → X) × (Code N × Code N → Bool)))
abbrev RightState (N : Nat) (T Z : Type) := Z × ((T → Code N) × (T → Z))

def leftMass (N : Nat) {P : X → Z → T} (d : RectSplit P) (μ μ' : X → ℝ)
    (x : LeftRaw N T X) : ℝ :=
  μ' x.1 * (prodMass (fun t => resample μ (d.left t)) x.2.1 * prodMass (coinLaw N) x.2.2)

def rightMass {P : X → Z → T} (d : RectSplit P) (ν ν' : Z → ℝ)
    (z : RightRaw T Z) : ℝ :=
  ν' z.1 * prodMass (fun t => resample ν (d.right t)) z.2

omit [Fintype Z] in
theorem leftMass_law (N : Nat) {P : X → Z → T} (d : RectSplit P) {μ μ' : X → ℝ}
    (hμ : IsLaw μ) (hμ' : IsLaw μ') : IsLaw (leftMass N d μ μ') :=
  product_law hμ' (product_law (prodLaw (fun t => resample_law hμ (d.left t)))
    (prodLaw (coinLaw_law N)))

omit [Fintype X] in
theorem rightMass_law {P : X → Z → T} (d : RectSplit P) {ν ν' : Z → ℝ}
    (hν : IsLaw ν) (hν' : IsLaw ν') : IsLaw (rightMass d ν ν') :=
  product_law hν' (prodLaw (fun t => resample_law hν (d.right t)))

def leftDecode (N : Nat) {P : X → Z → T} (d : RectSplit P) (μ μ' : X → ℝ)
    (x : LeftRaw N T X) : LeftState N T X :=
  (x.1,((fun t => encode N (localRatio μ μ' (d.left t))),x.2))

def rightDecode (N : Nat) {P : X → Z → T} (d : RectSplit P) (ν ν' : Z → ℝ)
    (z : RightRaw T Z) : RightState N T Z :=
  (z.1,((fun t => encode N (localRatio ν ν' (d.right t))),z.2))

def kernels {R I J : Type} {N : Nat} [DecidableEq X] [DecidableEq Z]
    (old new : LocalKernels R I J X Z) (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    LocalKernels R I J (LeftState N T X) (RightState N T Z) where
  f r a := push (leftDecode N ((hp r).split) (new.f r a) (old.f r a))
    (leftMass N ((hp r).split) (new.f r a) (old.f r a))
  g r b := push (rightDecode N ((hp r).split) (new.g r b) (old.g r b))
    (rightMass ((hp r).split) (new.g r b) (old.g r b))
  f_law r a := push_isLaw (leftDecode N ((hp r).split) (new.f r a) (old.f r a))
    (leftMass_law N ((hp r).split) (new.f_law r a) (old.f_law r a))
  g_law r b := push_isLaw (rightDecode N ((hp r).split) (new.g r b) (old.g r b))
    (rightMass_law ((hp r).split) (new.g_law r b) (old.g_law r b))

def view {N : Nat} (P : X → Z → T) (x : LeftState N T X) (z : RightState N T Z) :
    T × ChangeProtocol.Journal N × X × Z :=
  let t := P x.1 z.1
  let l := x.2.1 t
  let r := z.2.1 t
  (t,(l,r,x.2.2.2 (l,r)),x.2.2.1 t,z.2.2 t)

theorem rect_expect (μ : X → ℝ) (ν : Z → ℝ) (P : X → Z → Y) (f : Y → ℝ) :
    ∑ y, rectLaw μ ν P y * f y = ∑ x, μ x * (∑ z, ν z * f (P x z)) := by
  classical
  rw [rectLaw_push,Matching.push_expect,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

theorem raw_expect {N : Nat} {P : X → Z → T} (d : RectSplit P)
    {μ μ' : X → ℝ} {ν ν' : Z → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : T × ChangeProtocol.Journal N × X × Z → ℝ) (x : X) (z : Z) :
    let t := P x z
    let l := encode N (localRatio μ μ' (d.left t))
    let r := encode N (localRatio ν ν' (d.right t))
    (∑ a : T → X, ∑ m : Code N × Code N → Bool, ∑ b : T → Z,
      prodMass (fun t => resample μ (d.left t)) a *
        (prodMass (coinLaw N) m * (prodMass (fun t => resample ν (d.right t)) b *
          f (t,(l,r,m (l,r)),a t,b t)))) =
      ∑ a, resample μ (d.left t) a * (∑ k : Bool, coinLaw N (l,r) k *
        (∑ b, resample ν (d.right t) b * f (t,(l,r,k),a,b))) := by
  dsimp only
  let t := P x z
  let l := encode N (localRatio μ μ' (d.left t))
  let r := encode N (localRatio ν ν' (d.right t))
  change (∑ a : T → X, ∑ m : Code N × Code N → Bool, ∑ b : T → Z,
      prodMass (fun t => resample μ (d.left t)) a *
        (prodMass (coinLaw N) m * (prodMass (fun t => resample ν (d.right t)) b *
          f (t,(l,r,m (l,r)),a t,b t)))) =
      ∑ a, resample μ (d.left t) a * (∑ k : Bool, coinLaw N (l,r) k *
        (∑ b, resample ν (d.right t) b * f (t,(l,r,k),a,b)))
  simp only [← Finset.mul_sum]
  have hb (a : T → X) (m : Code N × Code N → Bool) :=
    table_expect (fun t => resample ν (d.right t)) (fun t => resample_law hν (d.right t))
      t (fun b => f (t,(l,r,m (l,r)),a t,b))
  calc
    _ = ∑ a : T → X, prodMass (fun t => resample μ (d.left t)) a *
        ∑ m : Code N × Code N → Bool, prodMass (coinLaw N) m *
          ∑ b, resample ν (d.right t) b * f (t,(l,r,m (l,r)),a t,b) := by
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      refine Finset.sum_congr rfl fun m _ => congrArg (_ * ·) ?_
      exact hb a m
    _ = ∑ a : T → X, prodMass (fun t => resample μ (d.left t)) a *
        ∑ k, coinLaw N (l,r) k * ∑ b, resample ν (d.right t) b * f (t,(l,r,k),a t,b) := by
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      exact table_expect (coinLaw N) (coinLaw_law N) (l,r)
        (fun k => ∑ b, resample ν (d.right t) b * f (t,(l,r,k),a t,b))
    _ = _ := table_expect (fun t => resample μ (d.left t)) (fun t => resample_law hμ (d.left t))
      t (fun a => ∑ k, coinLaw N (l,r) k * ∑ b, resample ν (d.right t) b * f (t,(l,r,k),a,b))

theorem view_expect {N : Nat} {P : X → Z → T} (d : RectSplit P)
    {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν)
    [DecidableEq X] [DecidableEq Z]
    (f : T × ChangeProtocol.Journal N × X × Z → ℝ) :
    (∑ y, rectLaw (push (leftDecode N d μ μ') (leftMass N d μ μ'))
      (push (rightDecode N d ν ν') (rightMass d ν ν')) (view P) y * f y) =
    ∑ t, rectLaw μ' ν' P t *
      (∑ a, resample μ (d.left t) a *
        (∑ k : Bool, coinLaw N (encode N (localRatio μ μ' (d.left t)),encode N (localRatio ν ν' (d.right t))) k *
          (∑ b, resample ν (d.right t) b *
            f (t,(encode N (localRatio μ μ' (d.left t)),encode N (localRatio ν ν' (d.right t)),k),a,b)))) := by
  rw [rect_expect]
  simp_rw [Matching.push_expect]
  rw [rect_expect]
  simp only [Fintype.sum_prod_type,leftMass,rightMass,leftDecode,rightDecode,view]
  
  simp only [Finset.mul_sum,mul_assoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  let F := fun (a : T → X) (m : Code N × Code N → Bool) (z : Z) (b : T → Z) =>
    let t := P x z
    let l := encode N (localRatio μ μ' (d.left t))
    let r := encode N (localRatio ν ν' (d.right t))
    μ' x * (prodMass (fun t => resample μ (d.left t)) a *
      (prodMass (coinLaw N) m * (ν' z * (prodMass (fun t => resample ν (d.right t)) b *
        f (t,(l,r,m (l,r)),a t,b t)))))
  change (∑ a, ∑ m, ∑ z, ∑ b, F a m z b) = _
  have he (a : T → X) : (∑ m, ∑ z, ∑ b, F a m z b) =
      ∑ z, ∑ m, ∑ b, F a m z b := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let t := P x z
  let l := encode N (localRatio μ μ' (d.left t))
  let r := encode N (localRatio ν ν' (d.right t))
  have hf (a : T → X) (m : Code N × Code N → Bool) (b : T → Z) :
      F a m z b = (μ' x * ν' z) *
        (prodMass (fun t => resample μ (d.left t)) a *
          (prodMass (coinLaw N) m * (prodMass (fun t => resample ν (d.right t)) b *
            f (t,(l,r,m (l,r)),a t,b t)))) := by
    dsimp only [F,t,l,r]
    ring
  simp_rw [hf]
  simp only [← Finset.mul_sum]
  have hr := raw_expect (μ' := μ') (ν' := ν') d hμ hν f x z
  dsimp only at hr
  simp only [← Finset.mul_sum] at hr
  rw [hr]
  simp only [mul_assoc]

end ChangeSampling
end
end Reach285
end

section

namespace Reach285
noncomputable section
open OutputGap Independent ChildProduct ChildSampling Correction ChangeProtocol ChangeSampling

namespace ChangeLaw
variable {R X Z P C A B : Type}
  [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B]

set_option synthInstance.maxSize 2048 in
abbrev Record (N c n : Nat) (P C A B : Type) :=
  History P C A B c × Bool × History P C A B (c+n) × (Code N × Code N)

set_option synthInstance.maxSize 2048 in
def codes (N : Nat) {T : Type} (p : X → Z → T) (hp : Rectangular p)
    (μ μ' : X → ℝ) (ν ν' : Z → ℝ) (t : T) : Code N × Code N :=
  (encode N (localRatio μ μ' ((hp.split).left t)),
   encode N (localRatio ν ν' ((hp.split).right t)))

set_option synthInstance.maxSize 2048 in
def recView {N c n : Nat} (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (v : History P C A B c × Journal N × X × Z) : Record N c n P C A B :=
  (v.1,v.2.1.2.2,resume π pad r v.2.2.1 v.2.2.2 v.2.1.2.2 v.1 n,(v.2.1.1,v.2.1.2.1))

set_option synthInstance.maxSize 2048 in
def encodeRecord {N c n : Nat} (v : Record N c n P C A B) :
    History P (Journal N × C) A B (c+n) :=
  liftHistory c (v.2.2.2.1,v.2.2.2.2,v.2.1) v.2.2.1

set_option synthInstance.maxSize 2048 in
def decodeRecord {N c n : Nat} (pad : C × A × B)
    (v : History P (Journal N × C) A B (c+n)) : Record N c n P C A B :=
  (takePrefix c pad (strip v),(kept c v).2.2,strip v,((kept c v).1,(kept c v).2.1))

set_option synthInstance.maxSize 2048 in
def recordMass (N c n : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (μ μ' : X → ℝ) (ν ν' : Z → ℝ) (v : Record N c n P C A B) : ℝ :=
  let p := π.trace c r
  let d := (π.prefix_rect c r).split
  let j := codes N p (π.prefix_rect c r) μ μ' ν ν' v.1
  rectLaw μ' ν' p v.1 *
    (coinLaw N j v.2.1 *
      (rectLaw (resample μ (d.left v.1)) (resample ν (d.right v.1))
        (fun a b => resume π pad r a b v.2.1 v.1 n) v.2.2.1 *
          (if v.2.2.2 = j then 1 else 0)))

set_option synthInstance.maxSize 2048 in
theorem record_expect (N c n : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    {μ μ' : X → ℝ} {ν ν' : Z → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : Record N c n P C A B → ℝ) :
    (∑ v, rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      (view (π.trace c r)) v * f (recView π pad r v)) =
    ∑ v, recordMass N c n π pad r μ μ' ν ν' v * f v := by
  rw [view_expect (π.prefix_rect c r).split hμ hν]
  simp only [recordMass,recView,Fintype.sum_prod_type (α₁ := History P C A B c)
      (α₂ := Bool × History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := Bool) (α₂ := History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := History P C A B (c+n)) (α₂ := Code N × Code N)]
  refine Finset.sum_congr rfl fun t _ => ?_
  let d := (π.prefix_rect c r).split
  let j := codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t
  let p := rectLaw μ' ν' (π.trace c r) t
  change p * (∑ a, resample μ (d.left t) a * ∑ k : Bool, coinLaw N j k *
      ∑ b, resample ν (d.right t) b * f (t,k,resume π pad r a b k t n,j)) =
    ∑ k : Bool, ∑ h : History P C A B (c+n), ∑ jj : Code N × Code N,
      p * (coinLaw N j k * (rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h * (if jj = j then 1 else 0))) * f (t,k,h,jj)
  have hs (k : Bool) (h : History P C A B (c+n)) :
      (∑ jj : Code N × Code N,
        p * (coinLaw N j k * (rectLaw (resample μ (d.left t)) (resample ν (d.right t))
          (fun a b => resume π pad r a b k t n) h * (if jj = j then 1 else 0))) * f (t,k,h,jj)) =
      p * (coinLaw N j k * rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h) * f (t,k,h,j) := by
    simp only [mul_ite,mul_zero,mul_one]
    rw [show (∑ jj : Code N × Code N,
      (if jj = j then p * (coinLaw N j k * rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h) else 0) * f (t,k,h,jj)) =
      ∑ jj : Code N × Code N, if jj = j then
        p * (coinLaw N j k * rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h) * f (t,k,h,jj) else 0 by
        refine Finset.sum_congr rfl fun jj _ => ?_
        split <;> simp]
    simp
  simp_rw [hs]
  simp only [mul_assoc,← Finset.mul_sum]
  apply congrArg (p * ·)
  conv_lhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (resample μ (d.left t) _) (coinLaw N j k)]
  simp only [← Finset.mul_sum]
  apply congrArg (coinLaw N j k * ·)
  exact (rect_expect _ _ _ (fun h => f (t,k,h,j))).symm

set_option synthInstance.maxSize 2048 in
theorem actual_expect {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : History P (Journal N × C) A B (c+n) → ℝ) :
    (∑ y, rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace (c+n) r) y * f y) =
    ∑ v : Record N c n P C A B, recordMass N c n π pad r μ μ' ν ν' v * f (encodeRecord v) := by
  rw [← record_expect N c n π pad r hμ hν (fun v => f (encodeRecord v))]
  rw [rect_expect,rect_expect]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  apply congrArg f
  rw [trace_late N c π pad n hn r x z]
  rfl

omit [Fintype P] [Fintype C] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in

set_option synthInstance.maxSize 2048 in
theorem accepted_domination (N c n : Nat) (hN : 0 < N) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν')
    (t : History P C A B c) (h : History P C A B (c+n)) :
    ∑ j : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,true,h,j) ≤
      rectLaw μ ν (fun a b => (π.trace c r a b,π.trace (c+n) r a b)) (t,h) := by
  let d := (π.prefix_rect c r).split
  let j := codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t
  have he : (∑ jj : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,true,h,jj)) =
      (rectLaw μ' ν' (π.trace c r) t * rate d N μ μ' ν ν' t) *
        rectLaw (resample μ (d.left t)) (resample ν (d.right t))
          (fun a b => resume π pad r a b true t n) h := by
    change (∑ jj : Code N × Code N, rectLaw μ' ν' (π.trace c r) t *
      (coinLaw N j true * (rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b true t n) h * (if jj = j then 1 else 0)))) = _
    simp only [← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
    change rectLaw μ' ν' (π.trace c r) t * (rate d N μ μ' ν ν' t *
      rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b true t n) h) = _
    ring
  rw [he]
  have hg := grid_continuation d hN hμ hν hμ' hν'
    (fun t a b => resume π pad r a b true t n) t h
  simpa only [resume_true] using hg

omit [Fintype P] [Fintype C] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in

set_option synthInstance.maxSize 2048 in
theorem rejected_padding (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (μ μ' : X → ℝ) (ν ν' : Z → ℝ)
    (t : History P C A B c) (h : History P C A B (c+n))
    (x₀ : X) (z₀ : Z) (hn : h ≠ resume π pad r x₀ z₀ false t n) :
    ∑ j : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,false,h,j) = 0 := by
  have hz (a : X) (b : Z) : resume π pad r a b false t n ≠ h :=
    fun he => hn (he.symm.trans (resume_false π pad r a x₀ b z₀ t n))
  simp only [recordMass,rectLaw,hz,if_false,Finset.sum_const_zero,zero_mul,mul_zero]

set_option synthInstance.maxSize 2048 in
theorem forget_codes (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (μ μ' : X → ℝ) (ν ν' : Z → ℝ)
    (t : History P C A B c) (b : Bool) (h : History P C A B (c+n)) :
    (∑ j : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,b,h,j)) =
      rectLaw μ' ν' (π.trace c r) t *
        (coinLaw N (codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t) b *
          rectLaw (resample μ ((π.prefix_rect c r).split.left t))
            (resample ν ((π.prefix_rect c r).split.right t))
            (fun x z => resume π pad r x z b t n) h) := by
  let j := codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t
  change (∑ jj : Code N × Code N, rectLaw μ' ν' (π.trace c r) t *
    (coinLaw N j b * (rectLaw (resample μ ((π.prefix_rect c r).split.left t))
      (resample ν ((π.prefix_rect c r).split.right t))
      (fun x z => resume π pad r x z b t n) h * (if jj = j then 1 else 0)))) = _
  simp only [← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
  rfl

set_option synthInstance.maxSize 2048 in
theorem accept_mass (N c n : Nat) (hN : 0 < N) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') :
    1 - tv (rectLaw μ ν (π.trace c r)) (rectLaw μ' ν' (π.trace c r)) - 4*(1/(N:ℝ)) ≤
      ∑ t : History P C A B c, ∑ h : History P C A B (c+n), ∑ j : Code N × Code N,
        recordMass N c n π pad r μ μ' ν ν' (t,true,h,j) := by
  have hm (t : History P C A B c) :=
    (IsLaw.rect (resample_law hμ ((π.prefix_rect c r).split.left t))
      (resample_law hν ((π.prefix_rect c r).split.right t))
        (fun x z => resume π pad r x z true t n)).mass
  simp only [forget_codes,← Finset.mul_sum,hm,mul_one]
  exact grid_mass (π.prefix_rect c r).split hN hμ hν hμ' hν'

set_option synthInstance.maxSize 2048 in
theorem old_marginal (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (t : History P C A B c) :
    (∑ b : Bool, ∑ h : History P C A B (c+n), ∑ j : Code N × Code N,
      recordMass N c n π pad r μ μ' ν ν' (t,b,h,j)) = rectLaw μ' ν' (π.trace c r) t := by
  have hm (b : Bool) :=
    (IsLaw.rect (resample_law hμ ((π.prefix_rect c r).split.left t))
      (resample_law hν ((π.prefix_rect c r).split.right t))
        (fun x z => resume π pad r x z b t n)).mass
  simp only [forget_codes,← Finset.mul_sum,hm,mul_one,(coinLaw_law N _).mass]

set_option synthInstance.maxSize 2048 in
theorem recordMass_law (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') :
    IsLaw (recordMass N c n π pad r μ μ' ν ν') := by
  constructor
  · intro v
    refine mul_nonneg ((hμ'.rect hν' _).nonneg _) (mul_nonneg ((coinLaw_law N _).nonneg _) ?_)
    refine mul_nonneg ((IsLaw.rect (resample_law hμ _) (resample_law hν _) _).nonneg _) ?_
    split <;> norm_num
  · simp only [Fintype.sum_prod_type (α₁ := History P C A B c)
      (α₂ := Bool × History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := Bool) (α₂ := History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := History P C A B (c+n)) (α₂ := Code N × Code N),
    old_marginal N c n π pad r hμ hν,(hμ'.rect hν' _).mass]

set_option synthInstance.maxSize 2048 in
theorem actual_push {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace (c+n) r) =
    push encodeRecord (recordMass N c n π pad r μ μ' ν ν') := by
  funext y
  have he := actual_expect hn π pad r (μ' := μ') (ν' := ν') hμ hν
    (fun v => if v = y then (1:ℝ) else 0)
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  simpa only [push,Finset.sum_filter] using he

set_option synthInstance.maxSize 2048 in
theorem supported_prefix (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (μ μ' : X → ℝ) (ν ν' : Z → ℝ)
    (v : Record N c n P C A B) (hv : recordMass N c n π pad r μ μ' ν ν' v ≠ 0) :
    takePrefix c pad v.2.2.1 = v.1 := by
  by_contra he
  have hz (x : X) (z : Z) : resume π pad r x z v.2.1 v.1 n ≠ v.2.2.1 := by
    intro h
    exact he ((congrArg (takePrefix c pad) h).symm.trans (resume_prefix π pad r x z v.2.1 v.1 n))
  apply hv
  simp only [recordMass,rectLaw,hz,if_false,Finset.sum_const_zero,zero_mul,mul_zero]

set_option synthInstance.maxSize 2048 in
theorem decoded_push {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    push (decodeRecord pad) (rectLaw
      (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace (c+n) r)) =
    recordMass N c n π pad r μ μ' ν ν' := by
  rw [actual_push hn π pad r hμ hν,push_comp]
  funext y
  unfold push
  rw [Finset.sum_filter]
  calc
    _ = ∑ v : Record N c n P C A B, if v = y then recordMass N c n π pad r μ μ' ν ν' v else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : recordMass N c n π pad r μ μ' ν ν' v = 0
      · simp [hv]
      · have he : decodeRecord pad (encodeRecord v) = v := by
          have hpre := supported_prefix N c n π pad r μ μ' ν ν' v hv
          simp only [decodeRecord,encodeRecord,strip_lift,kept_lift _ _ _ (by omega : c<c+n),hpre]
        rw [Function.comp_apply,he]
    _ = _ := by simp

omit [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in
set_option synthInstance.maxSize 2048 in
theorem takePrefix_trace (π : Rounds R X Z P C A B) (pad : C × A × B)
    (r : R) (x : X) (z : Z) (i c : Nat) (hi : i ≤ c) :
    takePrefix i pad (π.trace c r x z) = π.trace i r x z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction n with
  | zero => exact prefix_self pad _
  | succ n ih =>
    change takePrefix i pad (π.trace ((i+n)+1) r x z) = π.trace i r x z
    rw [Rounds.trace,prefix_snoc (by omega),ih (by omega)]

set_option synthInstance.maxSize 2048 in
theorem early_expect {N c i : Nat} (hi : i ≤ c) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : History P (Journal N × C) A B i → ℝ) :
    (∑ y, rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace i r) y * f y) =
    ∑ y, rectLaw μ' ν' (π.trace i r) y * f (liftHistory c (blank N) y) := by
  calc
    _ = ∑ v, rectLaw
        (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
        (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
        (view (π.trace c r)) v * f (liftHistory c (blank N) (takePrefix i pad v.1)) := by
      rw [rect_expect,rect_expect]
      refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
      refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
      rw [trace_early N c π pad i hi r x z,view,takePrefix_trace _ _ _ _ _ _ _ hi]
    _ = ∑ t, rectLaw μ' ν' (π.trace c r) t * f (liftHistory c (blank N) (takePrefix i pad t)) := by
      rw [view_expect (π.prefix_rect c r).split hμ hν]
      have hx (t : History P C A B c) := (resample_law hμ ((π.prefix_rect c r).split.left t)).mass
      have hz (t : History P C A B c) := (resample_law hν ((π.prefix_rect c r).split.right t)).mass
      simp only [← Finset.sum_mul,hz,one_mul,← Finset.mul_sum,(coinLaw_law N _).mass,mul_one,hx]
    _ = _ := by
      rw [rect_expect,rect_expect]
      simp only [takePrefix_trace _ _ _ _ _ _ _ hi]

set_option synthInstance.maxSize 2048 in
theorem early_push {N c i : Nat} (hi : i ≤ c) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace i r) =
    push (liftHistory c (blank N)) (rectLaw μ' ν' (π.trace i r)) := by
  funext y
  have he := early_expect hi π pad r (μ' := μ') (ν' := ν') hμ hν
    (fun v => if v = y then (1:ℝ) else 0)
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  simpa only [push,Finset.sum_filter] using he

end ChangeLaw
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap
open SelectFamily

namespace CheckerEmbedding
variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

set_option synthInstance.maxSize 4096 in
abbrev Extra (G S R : Type) := G × ((G → S) × R)
set_option synthInstance.maxSize 4096 in
abbrev CheckSeed (G H S L R : Type) := Seed (G × H) L (Extra G S R)
set_option synthInstance.maxSize 4096 in
abbrev Context (G H S L R : Type) := G × ((G → S) × ((G × H → L) × R))

set_option synthInstance.maxSize 4096 in
def extraLaw (A : InputFamily S I J) (ν : R → ℝ) (e : Extra G S R) : ℝ :=
  uniform G e.1 * (prodMass (fun _ => A.latent) e.2.1 * ν e.2.2)

set_option synthInstance.maxSize 4096 in
theorem extraLaw_law (A : InputFamily S I J) {ν : R → ℝ} (hν : IsLaw ν)
    (hg : 0 < Fintype.card G) : IsLaw (extraLaw (G := G) A ν) :=
  product_law (uniform_law hg) (product_law (prodLaw (fun _ => A.latent_law)) hν)

set_option synthInstance.maxSize 4096 in
def parentSeed (s : CheckSeed G H S L R) : R := s.2.2.2.2
set_option synthInstance.maxSize 4096 in
def fakeGroup (s : CheckSeed G H S L R) : G := s.2.2.1
set_option synthInstance.maxSize 4096 in
def trueGroup (s : CheckSeed G H S L R) : G := s.1.1

set_option synthInstance.maxSize 4096 in
def arrange (G H S L R : Type) :
    ((G × H) × (G × H → L)) × Extra G S R ≃ (G × H) × Context G H S L R where
  toFun x := (x.1.1,(x.2.1,(x.2.2.1,(x.1.2,x.2.2.2))))
  invFun x := ((x.1,x.2.2.2.1),(x.2.1,(x.2.2.1,x.2.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 4096 in
def fullEquiv (G H S L R : Type) [DecidableEq G] [DecidableEq H] :
    L × CheckSeed G H S L R ≃ (G × H) × Context G H S L R :=
  (contextEquiv (G × H) L (Extra G S R)).trans (arrange G H S L R)

set_option synthInstance.maxSize 4096 in
def weight (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : Context G H S L R) : ℝ :=
  uniform G v.1 * (prodMass (fun _ => A.latent) v.2.1 *
    (prodMass (fun _ => B.latent) v.2.2.1 * ν v.2.2.2))

set_option synthInstance.maxSize 4096 in
theorem weight_law (A : InputFamily S I J) (B : InputFamily L U V) {ν : R → ℝ}
    (hν : IsLaw ν) (hg : 0 < Fintype.card G) :
    IsLaw (weight (G := G) (H := H) A B ν) :=
  product_law (uniform_law hg) (product_law (prodLaw (fun _ => A.latent_law))
    (product_law (prodLaw (ι := G × H) (fun _ => B.latent_law)) hν))

set_option synthInstance.maxSize 4096 in
theorem context_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (ν : R → ℝ) (t : L × CheckSeed G H S L R) :
    B.context (seedLaw B (extraLaw A ν)) t =
      uniform (G × H) (fullEquiv G H S L R t).1 * weight A B ν (fullEquiv G H S L R t).2 := by
  rcases t with ⟨l,⟨k,w,g,θ,r⟩⟩
  change B.latent l * (uniform (G × H) k * (prodMass (fun _ => B.latent) w *
    (uniform G g * (prodMass (fun _ => A.latent) θ * ν r)))) =
    uniform (G × H) k * (uniform G g * (prodMass (fun _ => A.latent) θ *
      (prodMass (fun _ => B.latent) (merge k l w) * ν r)))
  rw [prodMass_merge]
  unfold restMass prodMass
  ring

set_option synthInstance.maxSize 4096 in
def central (A : InputFamily S I J) (g : CheckSeed G H S L R → G)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z) :
    LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z where
  f s c := mixture (prodMass (fun j => A.left (selector (g s) j) (s.2.2.2.1 j)))
    (fun y => κ.f (parentSeed s) (y,c))
  g s c := mixture (prodMass (fun j => A.right (selector (g s) j) (s.2.2.2.1 j)))
    (fun y => κ.g (parentSeed s) (y,c))
  f_law s _ := (prodLaw (fun j => A.left_law (selector (g s) j) (s.2.2.2.1 j))).mix (fun _ => κ.f_law ..)
  g_law s _ := (prodLaw (fun j => A.right_law (selector (g s) j) (s.2.2.2.1 j))).mix (fun _ => κ.g_law ..)

set_option synthInstance.maxSize 4096 in
theorem central_run (A : InputFamily S I J) (g : CheckSeed G H S L R → G)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (s : CheckSeed G H S L R) (c : G × H → U × V) :
    (central A g κ).run (fun s => p (parentSeed s)) s (arrayEquiv _ _ _ c) =
      mixture (prodMass (aLaws A (g s) s.2.2.2.1))
        (fun y => κ.run p (parentSeed s) (rawEquiv G H I J U V (c,y))) := by
  funext t
  change rectLaw (mixture (prodMass (fun j => A.left (selector (g s) j) (s.2.2.2.1 j)))
      (fun y => κ.f (parentSeed s) (y,fun k => (c k).1)))
    (mixture (prodMass (fun j => A.right (selector (g s) j) (s.2.2.2.1 j)))
      (fun y => κ.g (parentSeed s) (y,fun k => (c k).2))) (p (parentSeed s)) t = _
  rw [rectLaw_mix_product _ _ _ _ (hp (parentSeed s))]
  unfold mixture
  rw [← Equiv.sum_comp (arrayEquiv G I J).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  change prodMass (fun j => A.left (selector (g s) j) (s.2.2.2.1 j)) y *
    (prodMass (fun j => A.right (selector (g s) j) (s.2.2.2.1 j)) z *
      rectLaw (κ.f (parentSeed s) (y,fun k => (c k).1)) (κ.g (parentSeed s) (z,fun k => (c k).2))
        (p (parentSeed s)) t) = _
  simp only [aLaws,InputFamily.raw,prodMass,Finset.prod_mul_distrib,LocalKernels.run]
  simp only [arrayEquiv,rawEquiv,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  ring

set_option synthInstance.maxSize 4096 in
def selfSeed (s : CheckSeed G H S L R) : Seed (G × H) L (CheckSeed G H S L R) :=
  ⟨s.1,(s.2.1,s)⟩

set_option synthInstance.maxSize 4096 in
def embed (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z) :
    LocalKernels (CheckSeed G H S L R) U V X Z where
  f s a := (embedKernels B κ).f (selfSeed s) a
  g s b := (embedKernels B κ).g (selfSeed s) b
  f_law s a := (embedKernels B κ).f_law (selfSeed s) a
  g_law s b := (embedKernels B κ).g_law (selfSeed s) b

set_option synthInstance.maxSize 4096 in
theorem run_inserted (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (t : L × CheckSeed G H S L R) (b : Bool) (a : U × V) :
    (embed B κ).run p t.2 a =
      insertedChannel (bLaws B (merge t.2.1 t.1 t.2.2.1) b t.2.1)
        (fun q => κ.run p t.2 (arrayEquiv _ _ _ q)) t.2.1 a := by
  apply ChildSampling.run_inserted B κ p hp (selfSeed t.2) a
  intro j x
  change B.raw (OrFamily.active t.2.1 j.1 b) (merge t.2.1 t.1 t.2.2.1 j.1) x = _
  have hj : j.1 ≠ t.2.1 := j.2
  rw [OrFamily.active_other hj b,merge_other t.2.1 t.1 t.2.2.1 ⟨j.1,hj⟩]
  rfl

set_option synthInstance.maxSize 4096 in
theorem budget_average (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (ν : R → ℝ) (K : (G × H) × Context G H S L R → (G × H → U × V) → T → ℝ)
    (hK : ∀ (t : L × CheckSeed G H S L R) q,
      κ.run p t.2 (arrayEquiv _ _ _ q) = K (fullEquiv G H S L R t) q) :
    B.budget (embed B κ) (seedLaw B (extraLaw A ν)) p =
      (∑ i : G × H, ∑ v : Context G H S L R, weight A B ν v *
        infoBits (bZero B v.2.2.1 i) (insertedChannel (bZero B v.2.2.1) (K (i,v)) i)) /
        Fintype.card (G × H) := by
  classical
  let f := fun iv : (G × H) × Context G H S L R =>
    uniform (G × H) iv.1 * (weight A B ν iv.2 *
      infoBits (bZero B iv.2.2.2.1 iv.1)
        (insertedChannel (bZero B iv.2.2.2.1) (K iv) iv.1))
  unfold InputFamily.budget condInfoBits
  calc
    _ = ∑ t : L × CheckSeed G H S L R, f (fullEquiv G H S L R t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      change B.context (seedLaw B (extraLaw A ν)) t * infoBits (B.raw false t.1) ((embed B κ).run p t.2) = f (fullEquiv G H S L R t)
      rw [context_mass A B ν t,funext (run_inserted B κ p hp t false),bLaws_zero]
      rw [show (fun q => κ.run p t.2 (arrayEquiv _ _ _ q)) = K (fullEquiv G H S L R t) from funext (hK t)]
      have hz : B.raw false t.1 =
          bZero B (fullEquiv G H S L R t).2.2.2.1 (fullEquiv G H S L R t).1 := by
        change B.raw false t.1 = B.raw false (merge t.2.1 t.1 t.2.2.1 t.2.1)
        rw [merge_self]
      rw [hz]
      unfold f
      rw [mul_assoc]
      rfl
    _ = ∑ iv, f iv := Equiv.sum_comp _ _
    _ = _ := by
      simp only [f,Fintype.sum_prod_type (α₁ := G × H) (α₂ := Context G H S L R),
        uniform,← Finset.mul_sum,one_div]
      ring

set_option synthInstance.maxSize 4096 in
theorem budget_le_all (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (ν : R → ℝ) (hν : IsLaw ν) (hg : 0 < Fintype.card G)
    (K : Context G H S L R → (G × H → U × V) → T → ℝ)
    (hK : ∀ (t : L × CheckSeed G H S L R) q,
      κ.run p t.2 (arrayEquiv _ _ _ q) = K (fullEquiv G H S L R t).2 q)
    (hL : ∀ v q, IsLaw (K v q)) :
    B.budget (embed B κ) (seedLaw B (extraLaw A ν)) p ≤
      condInfoBits (weight A B ν) (fun v => prodMass (bZero B v.2.2.1)) K /
        Fintype.card (G × H) := by
  classical
  rw [budget_average A B κ p hp ν (fun iv => K iv.2) hK]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hW := (weight_law (H := H) A B hν hg).nonneg
  simp only [inserted_info]
  exact sum_condInfoBits_le (A := fun _ : G × H => U × V)
    (weight A B ν) (fun v => bZero B v.2.2.1) K hW
    (fun v i => (B.raw_law false (v.2.2.1 i)).nonneg) (fun v q => (hL v q).nonneg)

set_option synthInstance.maxSize 4096 in
theorem budget_le_group (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (ν : R → ℝ) (hν : IsLaw ν) (hg : 0 < Fintype.card G)
    (K : G × Context G H S L R → (G × H → U × V) → T → ℝ)
    (hK : ∀ (t : L × CheckSeed G H S L R) q,
      κ.run p t.2 (arrayEquiv _ _ _ q) =
        K ((fullEquiv G H S L R t).1.1,(fullEquiv G H S L R t).2) q)
    (hL : ∀ v q, IsLaw (K v q)) :
    B.budget (embed B κ) (seedLaw B (extraLaw A ν)) p ≤
      condInfoBits (fun v : G × Context G H S L R => uniform G v.1 * weight A B ν v.2)
        (fun v => prodMass (bZero B v.2.2.2.1)) K / Fintype.card H := by
  classical
  rw [budget_average A B κ p hp ν (fun iv => K (iv.1.1,iv.2)) hK]
  let w := fun v : G × Context G H S L R => uniform G v.1 * weight A B ν v.2
  let μ := fun v : G × Context G H S L R => bZero B v.2.2.2.1
  have hw : ∀ v, 0 ≤ w v := (product_law (uniform_law hg) (weight_law (H := H) A B hν hg)).nonneg
  have hm (v : G × Context G H S L R) (i : G × H) : IsLaw (μ v i) :=
    B.raw_law false _
  have hchosen := SelectBudget.chosen_group_budget w μ K hw hm hL Prod.fst
  rw [show productJoint w μ K = fun r => w r.2.1 * (prodMass (μ r.2.1) r.1 * K r.2.1 r.1 r.2.2) from rfl,
    jointCondInfo_kernel w (fun v => prodMass (μ v)) K hw (fun v => prodLaw (hm v)) hL] at hchosen
  have hsum :
      (∑ i : G × H, ∑ v : Context G H S L R, weight A B ν v *
        infoBits (bZero B v.2.2.1 i) (insertedChannel (bZero B v.2.2.1) (K (i.1,v)) i)) /
        Fintype.card (G × H) =
      (∑ x : H, condInfoBits w (fun v => μ v (v.1,x))
        (fun v => insertedChannel (μ v) (K v) (v.1,x))) / Fintype.card H := by
    simp only [condInfoBits,w,μ,Fintype.sum_prod_type (α₁ := G) (α₂ := H),
      Fintype.sum_prod_type (α₁ := G) (α₂ := Context G H S L R),Fintype.card_prod,
      Nat.cast_mul,uniform,mul_assoc,← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    ring
  rw [hsum]
  exact div_le_div_of_nonneg_right hchosen (by positivity)

section Corrected
variable {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

open ChangeProtocol ChangeSampling ChangeLaw

set_option synthInstance.maxSize 4096 in
def correctedCentral (N c : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) :
    LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V)
      (Left N c P C D E X) (Right N c P C D E Z) :=
  ChangeSampling.kernels (central A fakeGroup κ) (central A trueGroup κ)
    (fun s => π.trace c (parentSeed s)) (fun s => π.prefix_rect c (parentSeed s))

set_option synthInstance.maxSize 4096 in
def corrected (N c : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) :
    LocalKernels (CheckSeed G H S L R) U V (Left N c P C D E X) (Right N c P C D E Z) :=
  embed B (correctedCentral N c A κ π)

set_option synthInstance.maxSize 4096 in
def correctedRounds (N c : Nat) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    Rounds (CheckSeed G H S L R) (Left N c P C D E X) (Right N c P C D E Z) P (Journal N × C) D E :=
  (ChangeProtocol.rounds N c π pad).seedMap parentSeed

set_option synthInstance.maxSize 4096 in
def recordChannel (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    ChangeLaw.Record N c n P C D E → ℝ :=
  recordMass N c n π pad (parentSeed s)
    ((central A trueGroup κ).f s (arrayEquiv _ _ _ q).1)
    ((central A fakeGroup κ).f s (arrayEquiv _ _ _ q).1)
    ((central A trueGroup κ).g s (arrayEquiv _ _ _ q).2)
    ((central A fakeGroup κ).g s (arrayEquiv _ _ _ q).2)

set_option synthInstance.maxSize 4096 in
theorem recordChannel_law (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    IsLaw (recordChannel N c n A κ π pad s q) :=
  recordMass_law N c n π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)
    ((central A fakeGroup κ).f_law s _) ((central A fakeGroup κ).g_law s _)

set_option synthInstance.maxSize 4096 in
theorem early {N c i : Nat} (hi : i ≤ c) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace i) s (arrayEquiv _ _ _ q) =
      push (liftHistory c (blank N))
        ((central A fakeGroup κ).run (fun s => π.trace i (parentSeed s)) s (arrayEquiv _ _ _ q)) := by
  unfold LocalKernels.run
  rw [correctedRounds,Rounds.seedMap_trace]
  exact early_push hi π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)

set_option synthInstance.maxSize 4096 in
theorem late {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace (c+n)) s (arrayEquiv _ _ _ q) =
      push encodeRecord (recordChannel N c n A κ π pad s q) := by
  unfold LocalKernels.run
  rw [correctedRounds,Rounds.seedMap_trace]
  exact actual_push hn π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)

set_option synthInstance.maxSize 4096 in
theorem late_decoded {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    push (decodeRecord pad)
      ((correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace (c+n)) s (arrayEquiv _ _ _ q)) =
      recordChannel N c n A κ π pad s q := by
  unfold LocalKernels.run
  rw [correctedRounds,Rounds.seedMap_trace]
  exact decoded_push hn π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)

end Corrected
end CheckerEmbedding
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding
namespace CheckerBudget

variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

set_option synthInstance.maxSize 4096 in
def parentArrange (G H S L R : Type) :
    Latent G H S L × R ≃ H × CheckerEmbedding.Context G H S L R where
  toFun t := (t.1.1.2,(t.1.1.1,(t.1.2.1,(t.1.2.2,t.2))))
  invFun t := (((t.2.1,t.1),(t.2.2.1,t.2.2.2.1)),t.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 4096 in
theorem parent_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) (ν : R → ℝ)
    (t : Latent G H S L × R) :
    (family A B hg hh).context ν t =
      uniform H (parentArrange G H S L R t).1 * weight A B ν (parentArrange G H S L R t).2 := by
  change (uniform G t.1.1.1 * uniform H t.1.1.2) *
    (prodMass (fun _ => A.latent) t.1.2.1 * prodMass (fun _ => B.latent) t.1.2.2) * ν t.2 =
    uniform H t.1.1.2 * (uniform G t.1.1.1 * (prodMass (fun _ => A.latent) t.1.2.1 *
      (prodMass (fun _ => B.latent) t.1.2.2 * ν t.2)))
  ring

set_option synthInstance.maxSize 4096 in
def plain (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (v : CheckerEmbedding.Context G H S L R)
    (q : (G × H → U × V) × (G → I × J)) : T → ℝ :=
  κ.run p v.2.2.2 (rawEquiv G H I J U V q)

set_option synthInstance.maxSize 4096 in
def comparison (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (v : CheckerEmbedding.Context G H S L R)
    (q : G × H → U × V) : T → ℝ :=
  mixture (prodMass (aLaws A v.1 v.2.1)) (fun y => plain κ p v (q,y))

set_option synthInstance.maxSize 4096 in
theorem comparison_law (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (v : CheckerEmbedding.Context G H S L R) (q : G × H → U × V) :
    IsLaw (comparison A κ p v q) :=
  (prodLaw (fun j => A.raw_law (selector v.1 j) (v.2.1 j))).mix (fun _ => κ.run_law ..)

set_option synthInstance.maxSize 4096 in
theorem parent_budget_eq (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (p : R → X → Z → T) :
    (family A B hg hh).budget κ ν p =
      condInfoBits (weight A B ν) (fun v q => prodMass (bZero B v.2.2.1) q.1 *
        prodMass (aLaws A v.1 v.2.1) q.2) (plain κ p) := by
  rw [SelectFamily.parent_budget A B hg hh κ ν p]
  unfold condInfoBits
  let f := fun v : CheckerEmbedding.Context G H S L R => weight A B ν v *
    infoBits (fun q => prodMass (bZero B v.2.2.1) q.1 * prodMass (aLaws A v.1 v.2.1) q.2)
      (plain κ p v)
  calc
    _ = ∑ t : Latent G H S L × R, uniform H (parentArrange G H S L R t).1 *
      f (parentArrange G H S L R t).2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [parent_mass A B hg hh ν t]
      change uniform H t.1.1.2 * weight A B ν (parentArrange G H S L R t).2 *
        infoBits _ _ = _
      rw [mul_assoc]
      rfl
    _ = ∑ t : H × CheckerEmbedding.Context G H S L R, uniform H t.1 * f t.2 :=
      Equiv.sum_comp (parentArrange G H S L R) (fun t => uniform H t.1 * f t.2)
    _ = _ := by
      simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,(uniform_law hh).mass,one_mul]
      rfl

set_option synthInstance.maxSize 4096 in
theorem comparison_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) :
    condInfoBits (weight A B ν) (fun v => prodMass (bZero B v.2.2.1)) (comparison A κ p) ≤
      (family A B hg hh).budget κ ν p := by
  rw [parent_budget_eq A B hg hh κ ν p]
  exact SelectBudget.marginal_budget (weight A B ν) (fun v => prodMass (bZero B v.2.2.1))
    (fun v => prodMass (aLaws A v.1 v.2.1)) (plain κ p) (weight_law (H := H) A B hν hg).nonneg
    (fun v => prodLaw (fun k => B.raw_law false (v.2.2.1 k)))
    (fun v => prodLaw (fun j => A.raw_law (selector v.1 j) (v.2.1 j)))
    (fun v q => κ.run_law ..)

section Actual
open ChangeProtocol
variable {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

set_option synthInstance.maxSize 4096 in
theorem early_budget {N c i : Nat} (hi : i ≤ c) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    B.budget (corrected N c A B κ π) (seedLaw B (extraLaw A ν)) ((correctedRounds N c π pad).trace i) ≤
      (family A B hg hh).budget κ ν (π.trace i) / Fintype.card (G × H) := by
  classical
  let K := fun (v : CheckerEmbedding.Context G H S L R) q => push (liftHistory c (blank N)) (comparison A κ (π.trace i) v q)
  have he (t : L × CheckSeed G H S L R) (q : G × H → U × V) :
      (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace i) t.2 (arrayEquiv _ _ _ q) =
        K (fullEquiv G H S L R t).2 q := by
    rw [CheckerEmbedding.early hi A κ π pad t.2 q,
      central_run A fakeGroup κ (π.trace i) (π.prefix_rect i) t.2 q]
    rfl
  have hL (v : CheckerEmbedding.Context G H S L R) (q : G × H → U × V) : IsLaw (K v q) :=
    push_isLaw _ (comparison_law A κ (π.trace i) v q)
  have hb := budget_le_all A B (correctedCentral N c A κ π) ((correctedRounds N c π pad).trace i)
    ((correctedRounds N c π pad).prefix_rect i) ν hν hg K he hL
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (comparison_budget A B hg hh κ ν hν (π.trace i))
  unfold condInfoBits
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
    ((weight_law (H := H) A B hν hg).nonneg v)
  exact infoBits_push_output_le (liftHistory c (blank N))
    (prodLaw (fun k => B.raw_law false (v.2.2.1 k))) (comparison_law A κ (π.trace i) v)

end Actual
end CheckerBudget
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding CheckerBudget
open Correction ChangeProtocol ChangeSampling ChangeLaw

namespace CheckerLate
variable {G H S L I J U V R X Z P C D E : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

set_option synthInstance.maxSize 4096 in
abbrev GroupContext (G H S L R : Type) := G × CheckerEmbedding.Context G H S L R

set_option synthInstance.maxSize 4096 in
def groupWeight (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : GroupContext G H S L R) : ℝ := uniform G v.1 * weight A B ν v.2

set_option synthInstance.maxSize 4096 in
theorem groupWeight_law (A : InputFamily S I J) (B : InputFamily L U V)
    {ν : R → ℝ} (hν : IsLaw ν) (hg : 0 < Fintype.card G) :
    IsLaw (groupWeight (G := G) (H := H) A B ν) :=
  product_law (uniform_law hg) (weight_law (H := H) A B hν hg)

set_option synthInstance.maxSize 4096 in
def seedOf (v : GroupContext G H S L R) (x : H) : CheckSeed G H S L R :=
  ⟨(v.1,x),(fun j => v.2.2.2.1 j.1,(v.2.1,(v.2.2.1,v.2.2.2.2)))⟩

set_option synthInstance.maxSize 4096 in
def swap (G H S L R : Type) : GroupContext G H S L R ≃ GroupContext G H S L R where
  toFun v := (v.2.1,(v.1,v.2.2))
  invFun v := (v.2.1,(v.1,v.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 4096 in
theorem swap_mass (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : GroupContext G H S L R) :
    groupWeight A B ν (swap G H S L R v) = groupWeight A B ν v := by
  let a := prodMass (fun _ => A.latent) v.2.2.1 *
      (prodMass (fun _ => B.latent) v.2.2.2.1 * ν v.2.2.2.2)
  change uniform G v.2.1 * (uniform G v.1 * a) = uniform G v.1 * (uniform G v.2.1 * a)
  ring

set_option synthInstance.maxSize 4096 in
def centralLaw (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (v : GroupContext G H S L R) (q : G × H → U × V) : ChangeLaw.Record N c n P C D E → ℝ :=
  recordChannel N c n A κ π pad (seedOf v x₀) q

set_option synthInstance.maxSize 4096 in
theorem centralLaw_law (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (v : GroupContext G H S L R) (q : G × H → U × V) : IsLaw (centralLaw N c n A κ π pad x₀ v q) :=
  recordChannel_law N c n A κ π pad (seedOf v x₀) q

set_option synthInstance.maxSize 4096 in
theorem record_at (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (t : L × CheckSeed G H S L R) (q : G × H → U × V) :
    recordChannel N c n A κ π pad t.2 q =
      centralLaw N c n A κ π pad x₀
        ((fullEquiv G H S L R t).1.1,(fullEquiv G H S L R t).2) q := rfl

set_option synthInstance.maxSize 4096 in
theorem record_budget {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) :
    B.budget (corrected N c A B κ π) (seedLaw B (extraLaw A ν)) ((correctedRounds N c π pad).trace (c+n)) ≤
      condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
        (centralLaw N c n A κ π pad x₀) / Fintype.card H := by
  classical
  let K := fun (v : GroupContext G H S L R) q => push encodeRecord (centralLaw N c n A κ π pad x₀ v q)
  have he (t : L × CheckSeed G H S L R) (q : G × H → U × V) :
      (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace (c+n)) t.2 (arrayEquiv _ _ _ q) =
        K ((fullEquiv G H S L R t).1.1,(fullEquiv G H S L R t).2) q := by
    rw [CheckerEmbedding.late hn A κ π pad t.2 q,record_at N c n A κ π pad x₀ t q]
  have hL (v : GroupContext G H S L R) (q : G × H → U × V) : IsLaw (K v q) :=
    push_isLaw _ (centralLaw_law N c n A κ π pad x₀ v q)
  have hb := budget_le_group A B (correctedCentral N c A κ π) ((correctedRounds N c π pad).trace (c+n))
    ((correctedRounds N c π pad).prefix_rect (c+n)) ν hν hg K he hL
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold condInfoBits
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
    ((groupWeight_law (H := H) A B hν hg).nonneg v)
  exact infoBits_push_output_le encodeRecord
    (prodLaw (fun k => B.raw_law false (v.2.2.2.1 k))) (centralLaw_law N c n A κ π pad x₀ v)

set_option synthInstance.maxSize 4096 in
theorem comparison_group_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (i : Nat) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) v.2) ≤ (family A B hg hh).budget κ ν (π.trace i) := by
  have he : condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) v.2) =
      condInfoBits (weight A B ν) (fun v => prodMass (bZero B v.2.2.1)) (comparison A κ (π.trace i)) := by
    unfold condInfoBits
    simp only [groupWeight,Fintype.sum_prod_type (α₁ := G) (α₂ := CheckerEmbedding.Context G H S L R),
      mul_assoc,← Finset.mul_sum,← Finset.sum_mul,(uniform_law hg).mass,one_mul]
  rw [he]
  exact comparison_budget A B hg hh κ ν hν (π.trace i)

set_option synthInstance.maxSize 4096 in
theorem true_group_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (i : Nat) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) (v.1,v.2.2)) ≤ (family A B hg hh).budget κ ν (π.trace i) := by
  have he : condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) (v.1,v.2.2)) =
      condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
        (fun v => comparison A κ (π.trace i) v.2) := by
    unfold condInfoBits
    rw [← Equiv.sum_comp (swap G H S L R)
      (fun v => groupWeight A B ν v * infoBits (prodMass (bZero B v.2.2.2.1))
        (comparison A κ (π.trace i) v.2))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [swap_mass]
    rfl
  rw [he]
  exact comparison_group_budget A B hg hh κ ν hν π i

set_option synthInstance.maxSize 4096 in
theorem rect_map {T W : Type} [Fintype T] [Fintype W] [DecidableEq T] [DecidableEq W]
    (f : T → W) (μ : X → ℝ) (ν : Z → ℝ) (p : X → Z → T) :
    push f (rectLaw μ ν p) = rectLaw μ ν (fun a b => f (p a b)) := by
  rw [rectLaw_push,push_comp,rectLaw_push]
  rfl

set_option synthInstance.maxSize 4096 in
theorem parent_prefix_mono (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (c j : Nat) (hc : c ≤ j) :
    (family A B hg hh).budget κ ν (π.trace c) ≤ (family A B hg hh).budget κ ν (π.trace j) := by
  classical
  unfold InputFamily.budget condInfoBits
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (((family A B hg hh).context_law hν).nonneg t)
  have he (q : ((G → I) × (G × H → U)) × ((G → J) × (G × H → V))) :
      push (takePrefix c pad) (κ.run (π.trace j) t.2 q) = κ.run (π.trace c) t.2 q := by
    unfold LocalKernels.run
    rw [rect_map]
    congr 1
    funext a b
    exact takePrefix_trace π pad t.2 a b c j hc
  have h := infoBits_push_output_le (takePrefix c pad) ((family A B hg hh).raw_law false t.1)
    (κ.run_law (π.trace j) t.2)
  simpa only [he] using h

set_option synthInstance.maxSize 4096 in
def truePair (c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (v : GroupContext G H S L R) (q : G × H → U × V) :
    History P C D E c × History P C D E (c+n) → ℝ :=
  push (fun t => (takePrefix c pad t,t)) (comparison A κ (π.trace (c+n)) (v.1,v.2.2) q)

set_option synthInstance.maxSize 4096 in
theorem truePair_law (c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (v : GroupContext G H S L R) (q : G × H → U × V) : IsLaw (truePair c n A κ π pad v q) :=
  push_isLaw _ (comparison_law A κ (π.trace (c+n)) (v.1,v.2.2) q)

set_option synthInstance.maxSize 4096 in
theorem truePair_rect (c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (v : GroupContext G H S L R) (q : G × H → U × V) :
    truePair c n A κ π pad v q =
      rectLaw ((central A trueGroup κ).f (seedOf v x₀) (arrayEquiv _ _ _ q).1)
        ((central A trueGroup κ).g (seedOf v x₀) (arrayEquiv _ _ _ q).2)
        (fun a b => (π.trace c (parentSeed (seedOf v x₀)) a b,
          π.trace (c+n) (parentSeed (seedOf v x₀)) a b)) := by
  have he := central_run A trueGroup κ (π.trace (c+n)) (π.prefix_rect (c+n)) (seedOf v x₀) q
  change _ = _
  unfold truePair
  rw [show comparison A κ (π.trace (c+n)) (v.1,v.2.2) q = _ from he.symm]
  unfold LocalKernels.run
  rw [rect_map]
  congr 1
  funext a b
  rw [takePrefix_trace π pad _ _ _ c (c+n) (by omega)]

set_option synthInstance.maxSize 4096 in
theorem pair_budget (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1)) (truePair c n A κ π pad) ≤
      (family A B hg hh).budget κ ν (π.trace (c+n)) := by
  refine le_trans ?_ (true_group_budget A B hg hh κ ν hν π (c+n))
  unfold condInfoBits
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
    ((groupWeight_law (H := H) A B hν hg).nonneg v)
  exact infoBits_push_output_le (fun t => (takePrefix c pad t,t))
    (prodLaw (fun k => B.raw_law false (v.2.2.2.1 k)))
    (comparison_law A κ (π.trace (c+n)) (v.1,v.2.2))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 400000 in

theorem late_joint_bound {c n m : Nat} (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (x₀ : H) (a₀ : X) (b₀ : Z) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν (π.trace (c+n)) ≤ M) :
    jointCondInfo (productJoint (groupWeight A B ν) (fun v => bZero B v.2.2.2.1)
        (centralLaw (2^m) c n A κ π pad x₀)) ≤ 2*M + (8*m+64 : Nat) + 2 := by
  classical
  let w := groupWeight (G := G) (H := H) A B ν
  let μ := fun v : GroupContext G H S L R => bZero B v.2.2.2.1
  let K := centralLaw (L := L) (2^m) c n A κ π pad x₀
  let TK := truePair (L := L) c n A κ π pad
  let sim := productJoint w μ K
  let trueLaw := productJoint w μ TK
  have hw : IsLaw w := groupWeight_law (G := G) (H := H) A B hν hg
  have hm (v : GroupContext G H S L R) (i : G × H) : IsLaw (μ v i) := B.raw_law false _
  have hK : ∀ v q, IsLaw (K v q) := centralLaw_law (L := L) (2^m) c n A κ π pad x₀
  have hL : ∀ v q, IsLaw (TK v q) := truePair_law (L := L) c n A κ π pad
  have hsim : IsLaw sim := by
    change IsLaw (fun (r : (G × H → U × V) × GroupContext G H S L R × ChangeLaw.Record (2^m) c n P C D E) => w r.2.1 * (prodMass (μ r.2.1) r.1 * K r.2.1 r.1 r.2.2))
    constructor
    · exact fun r => mul_nonneg (hw.nonneg _) (mul_nonneg ((prodLaw (hm r.2.1)).nonneg _) ((hK _ _).nonneg _))
    · simp only [Fintype.sum_prod_type (α₁ := G × H → U × V),
        Fintype.sum_prod_type (α₁ := GroupContext G H S L R),← Finset.mul_sum,(hK _ _).mass,mul_one]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,(prodLaw (hm _)).mass,mul_one,hw.mass]
  have htrue : IsLaw trueLaw := by
    change IsLaw (fun (r : (G × H → U × V) × GroupContext G H S L R × History P C D E c × History P C D E (c+n)) => w r.2.1 * (prodMass (μ r.2.1) r.1 * TK r.2.1 r.1 r.2.2))
    constructor
    · exact fun r => mul_nonneg (hw.nonneg _) (mul_nonneg ((prodLaw (hm r.2.1)).nonneg _) ((hL _ _).nonneg _))
    · simp only [Fintype.sum_prod_type (α₁ := G × H → U × V),
        Fintype.sum_prod_type (α₁ := GroupContext G H S L R),← Finset.mul_sum,(hL _ _).mass,mul_one]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,(prodLaw (hm _)).mass,mul_one,hw.mass]
  have hdom (u : (G × H → U × V) × (GroupContext G H S L R × History P C D E c) × History P C D E (c+n)) :
      simSlice sim true u ≤ JointInfo.condThird trueLaw u := by
    rcases u with ⟨q,⟨v,t⟩,h⟩
    change (∑ j, w v * (prodMass (μ v) q * K v q (t,true,h,j))) ≤
      w v * (prodMass (μ v) q * TK v q (t,h))
    simp only [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw.nonneg v)
    apply mul_le_mul_of_nonneg_left _ ((prodLaw (hm v)).nonneg q)
    unfold K centralLaw recordChannel TK
    rw [truePair_rect c n A κ π pad x₀ v q]
    exact accepted_domination (2^m) c n (by positivity) π pad _
      ((central A trueGroup κ).f_law ..) ((central A trueGroup κ).g_law ..)
      ((central A fakeGroup κ).f_law ..) ((central A fakeGroup κ).g_law ..) t h
  let pad' := fun v : GroupContext G H S L R × History P C D E c =>
    resume π pad (parentSeed (seedOf v.1 x₀)) a₀ b₀ false v.2 n
  have hpad (q : G × H → U × V) (v : GroupContext G H S L R × History P C D E c)
      (h : History P C D E (c+n)) (hv : h ≠ pad' v) : simSlice sim false (q,v,h) = 0 := by
    change (∑ j, w v.1 * (prodMass (μ v.1) q * K v.1 q (v.2,false,h,j))) = 0
    simp only [← Finset.mul_sum]
    unfold K centralLaw recordChannel
    rw [rejected_padding (2^m) c n π pad _ _ _ _ _ v.2 h a₀ b₀ hv,mul_zero,mul_zero]
  have hd : JointInfo.dropLast sim = productJoint w μ (fun v => comparison A κ (π.trace c) v.2) := by
    funext r
    rcases r with ⟨q,v,t⟩
    change (∑ j : Bool × History P C D E (c+n) × (Code (2^m) × Code (2^m)),
      w v * (prodMass (μ v) q * K v q (t,j))) =
      w v * (prodMass (μ v) q * comparison A κ (π.trace c) v.2 q t)
    simp only [← Finset.mul_sum,Fintype.sum_prod_type (α₁ := Bool)
      (α₂ := History P C D E (c+n) × (Code (2^m) × Code (2^m))),
      Fintype.sum_prod_type (α₁ := History P C D E (c+n)) (α₂ := Code (2^m) × Code (2^m))]
    apply congrArg (w v * ·)
    apply congrArg (prodMass (μ v) q * ·)
    unfold K centralLaw recordChannel
    rw [old_marginal (2^m) c n π pad _ ((central A trueGroup κ).f_law ..) ((central A trueGroup κ).g_law ..)]
    have he := central_run A fakeGroup κ (π.trace c) (π.prefix_rect c) (seedOf v x₀) q
    exact congrFun he t
  have hMc : jointCondInfo (JointInfo.dropLast sim) ≤ M := by
    rw [hd,show productJoint w μ (fun v => comparison A κ (π.trace c) v.2) =
      fun r => w r.2.1 * (prodMass (μ r.2.1) r.1 * comparison A κ (π.trace c) r.2.1.2 r.1 r.2.2) from rfl,
      jointCondInfo_kernel _ _ _ hw.nonneg (fun v => prodLaw (hm v)) (fun v q => comparison_law A κ (π.trace c) v.2 q)]
    exact (comparison_group_budget A B hg hh κ ν hν π c).trans
      ((parent_prefix_mono A B hg hh κ ν hν π pad c (c+n) (by omega)).trans hM)
  have hMj : jointCondInfo trueLaw ≤ M := by
    change jointCondInfo (fun r => w r.2.1 * (prodMass (μ r.2.1) r.1 * TK r.2.1 r.1 r.2.2)) ≤ M
    rw [jointCondInfo_kernel _ _ _ hw.nonneg (fun v => prodLaw (hm v)) hL]
    exact (pair_budget c n A B hg hh κ ν hν π pad).trans hM
  have hwidth : Fintype.card (Code (2^m) × Code (2^m)) ≤ 2^(3*m+1+ (3*m+1)) :=
    (code_fits m).pair (code_fits m)
  have hb := correction_information_budget hsim htrue hdom pad' hpad hwidth hMc hMj le_rfl
  change jointCondInfo sim ≤ _
  apply hb.trans
  push_cast
  linarith only [show (0:ℝ) ≤ m by positivity]

end CheckerLate
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding CheckerBudget CheckerLate
open Correction ChangeProtocol ChangeSampling ChangeLaw

namespace CheckerError

variable {G H S L I J U V R X Z P C D E : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

set_option synthInstance.maxSize 4096 in
abbrev Full (G H S L R : Type) := (G × H) × CheckerEmbedding.Context G H S L R
set_option synthInstance.maxSize 4096 in
def fullWeight (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : Full G H S L R) : ℝ := uniform (G × H) v.1 * weight A B ν v.2

set_option synthInstance.maxSize 4096 in
theorem fullWeight_law (A : InputFamily S I J) (B : InputFamily L U V)
    {ν : R → ℝ} (hν : IsLaw ν) (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) :
    IsLaw (fullWeight (G := G) (H := H) A B ν) :=
  product_law (uniform_law (by simp [Fintype.card_prod,hg,hh]))
    (weight_law (H := H) A B hν hg)

set_option synthInstance.maxSize 4096 in
def fullRaw (B : InputFamily L U V) (z : Bool) (v : Full G H S L R) (q : G × H → U × V) : ℝ :=
  prodMass (bLaws B v.2.2.2.1 z v.1) q

set_option synthInstance.maxSize 4096 in
theorem fullRaw_law (B : InputFamily L U V) (z : Bool) (v : Full G H S L R) :
    IsLaw (fullRaw B z v) := prodLaw (fun _ => B.raw_law ..)

set_option synthInstance.maxSize 4096 in
def groupOf (v : Full G H S L R) : GroupContext G H S L R := (v.1.1,v.2)
set_option synthInstance.maxSize 4096 in
def parentOf (v : Full G H S L R) : Latent G H S L × R :=
  ((v.1,(v.2.2.1,v.2.2.2.1)),v.2.2.2.2)

set_option synthInstance.maxSize 4096 in
def project {N c n : Nat} (r : ChangeLaw.Record N c n P C D E) :
    (History P C D E c × History P C D E (c+n)) × Bool :=
  ((r.1,r.2.2.1),r.2.1)

set_option synthInstance.maxSize 4096 in
theorem project_apply {N c n : Nat} (p : ChangeLaw.Record N c n P C D E → ℝ)
    (t : History P C D E c) (h : History P C D E (c+n)) (b : Bool) :
    push project p ((t,h),b) = ∑ j : Code N × Code N, p (t,b,h,j) := by
  unfold push
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type (α₁ := History P C D E c),
    Fintype.sum_prod_type (α₁ := Bool),Fintype.sum_prod_type (α₁ := History P C D E (c+n))]
  simp [project,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq']

set_option synthInstance.maxSize 4096 in
def truth (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (z : Bool) (v : Full G H S L R) :
    History P C D E c × History P C D E (c+n) → ℝ :=
  mixture (fullRaw B z v) (truePair c n A κ π pad (groupOf v))

set_option synthInstance.maxSize 4096 in
def sim (N c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (v : Full G H S L R) :
    (History P C D E c × History P C D E (c+n)) × Bool → ℝ :=
  mixture (fullRaw B z v) (fun q => push project (centralLaw N c n A κ π pad x₀ (groupOf v) q))

set_option synthInstance.maxSize 4096 in
theorem truth_law (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (z : Bool) (v : Full G H S L R) :
    IsLaw (truth c n A B κ π pad z v) :=
  (fullRaw_law B z v).mix (truePair_law c n A κ π pad (groupOf v))

set_option synthInstance.maxSize 4096 in
theorem sim_law (N c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (v : Full G H S L R) :
    IsLaw (sim N c n A B κ π pad x₀ z v) :=
  (fullRaw_law B z v).mix (fun q => push_isLaw project (centralLaw_law N c n A κ π pad x₀ (groupOf v) q))

set_option synthInstance.maxSize 4096 in
theorem dominates (N c n : Nat) (hN : 0 < N) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (v : Full G H S L R)
    (p : History P C D E c × History P C D E (c+n)) :
    sim N c n A B κ π pad x₀ z v (p,true) ≤ truth c n A B κ π pad z v p := by
  unfold sim truth mixture
  refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ ((fullRaw_law B z v).nonneg q)
  rcases p with ⟨t,h⟩
  change push project (centralLaw N c n A κ π pad x₀ (groupOf v) q) ((t,h),true) ≤ _
  rw [project_apply, truePair_rect c n A κ π pad x₀ (groupOf v) q]
  exact accepted_domination N c n hN π pad (parentSeed (seedOf (groupOf v) x₀))
    ((central A trueGroup κ).f_law ..) ((central A trueGroup κ).g_law ..)
    ((central A fakeGroup κ).f_law ..) ((central A fakeGroup κ).g_law ..) t h

set_option synthInstance.maxSize 4096 in
def gap (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (c : Nat) (v : Full G H S L R) (q : G × H → U × V) : ℝ :=
  tv (comparison A κ (π.trace c) (v.1.1,v.2.2) q) (comparison A κ (π.trace c) v.2 q)

set_option synthInstance.maxSize 4096 in
theorem conditional_loss (N c n : Nat) (hN : 0 < N) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (v : Full G H S L R) :
    1 - (∑ p, sim N c n A B κ π pad x₀ false v (p,true)) ≤
      (∑ q, fullRaw B false v q * gap A κ π c v q) + 4*(1/(N:ℝ)) := by
  have he (q : G × H → U × V) :
      1 - gap A κ π c v q - 4*(1/(N:ℝ)) ≤
        ∑ p : History P C D E c × History P C D E (c+n),
          push project (centralLaw N c n A κ π pad x₀ (groupOf v) q) (p,true) := by
    simp only [Fintype.sum_prod_type (α₁ := History P C D E c) (α₂ := History P C D E (c+n)),project_apply]
    have h := accept_mass N c n hN π pad (parentSeed (seedOf (groupOf v) x₀))
      ((central A trueGroup κ).f_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).1)
      ((central A trueGroup κ).g_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).2)
      ((central A fakeGroup κ).f_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).1)
      ((central A fakeGroup κ).g_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).2)
    have ht := central_run A trueGroup κ (π.trace c) (π.prefix_rect c) (seedOf (groupOf v) x₀) q
    have hf := central_run A fakeGroup κ (π.trace c) (π.prefix_rect c) (seedOf (groupOf v) x₀) q
    unfold LocalKernels.run at ht hf
    rw [ht,hf] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) fun q _ =>
    mul_le_mul_of_nonneg_left (he q) ((fullRaw_law B false v).nonneg q)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,(fullRaw_law B false v).mass,one_mul] at h
  unfold sim mixture
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  linarith only [h]

set_option synthInstance.maxSize 4096 in
def selectorArrange (G H S L U V R : Type) :
    Full G H S L R × (G × H → U × V) ≃ G × SelectorSwitch.Context G H S L U V R where
  toFun w := (w.1.2.1,(parentOf w.1,w.2))
  invFun w := ((w.2.1.1.1,(w.1,(w.2.1.1.2.1,(w.2.1.1.2.2,w.2.1.2)))),w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 4096 in
theorem fullWeight_eq (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) (ν : R → ℝ)
    (v : Full G H S L R) :
    fullWeight A B ν v = uniform G v.2.1 * (family A B hg hh).context ν (parentOf v) := by
  change uniform (G × H) v.1 * (uniform G v.2.1 *
    (prodMass (fun _ => A.latent) v.2.2.1 * (prodMass (fun _ => B.latent) v.2.2.2.1 * ν v.2.2.2.2))) =
    uniform G v.2.1 * ((uniform G v.1.1 * uniform H v.1.2) *
      (prodMass (fun _ => A.latent) v.2.2.1 * prodMass (fun _ => B.latent) v.2.2.2.1) * ν v.2.2.2.2)
  unfold uniform
  rw [Fintype.card_prod,Nat.cast_mul]
  ring

set_option synthInstance.maxSize 4096 in
theorem mean_gap (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E)
    (u c : Nat) (M : Nat → ℝ) (epsA : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hu : Fintype.card C ≤ 2^u)
    (hM : ∀ i ≤ c, (family A B hg hh).budget κ ν (π.trace i) ≤ M i) :
    (∑ v : Full G H S L R, fullWeight A B ν v * (∑ q, fullRaw B false v q * gap A κ π c v q)) ≤ 2*epsA := by
  let f := fun w : G × SelectorSwitch.Context G H S L U V R =>
    uniform G w.1 * SelectorSwitch.weight A B hg hh ν w.2 *
      tv (SelectorSwitch.selectMix A κ (π.trace c) w.2 (selector w.2.1.1.1.1))
        (SelectorSwitch.selectMix A κ (π.trace c) w.2 (selector w.1))
  calc
    _ = ∑ w : Full G H S L R × (G × H → U × V), f (selectorArrange G H S L U V R w) := by
      rw [Fintype.sum_prod_type (α₁ := Full G H S L R) (α₂ := G × H → U × V)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun q _ => ?_
      rw [fullWeight_eq A B hg hh ν v]
      unfold fullRaw
      rw [bLaws_zero]
      change uniform G v.2.1 * (family A B hg hh).context ν (parentOf v) *
        (prodMass (bZero B v.2.2.2.1) q * gap A κ π c v q) =
        uniform G v.2.1 * ((family A B hg hh).context ν (parentOf v) *
          prodMass (bZero B v.2.2.2.1) q) * gap A κ π c v q
      ring
    _ = ∑ w, f w := Equiv.sum_comp _ _
    _ ≤ _ := SelectorSwitch.equation4 A B hg hh κ ν hν π u c M epsA hA hu hM

set_option synthInstance.maxSize 4096 in
theorem sim_at {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (t : L × CheckSeed G H S L R) :
    push (fun h => project (decodeRecord pad h))
      (mixture (B.raw z t.1) ((corrected N c A B κ π).run ((correctedRounds N c π pad).trace (c+n)) t.2)) =
      sim N c n A B κ π pad x₀ z (fullEquiv G H S L R t) := by
  let p := (correctedRounds (G := G) (H := H) (S := S) (L := L) N c π pad).trace (c+n)
  have he : (corrected N c A B κ π).run p t.2 =
      insertedChannel (bLaws B (merge t.2.1 t.1 t.2.2.1) z t.2.1)
        (fun q => (correctedCentral N c A κ π).run p t.2 (arrayEquiv _ _ _ q)) t.2.1 :=
    funext (run_inserted B _ p ((correctedRounds N c π pad).prefix_rect (c+n)) t z)
  have hz : B.raw z t.1 = bLaws B (merge t.2.1 t.1 t.2.2.1) z t.2.1 t.2.1 := by
    simp [bLaws,OrFamily.active,merge_self]
  change push (fun h => project (decodeRecord pad h)) (mixture (B.raw z t.1) ((corrected N c A B κ π).run p t.2)) = _
  rw [he,hz,inserted_mix,push_mixture]
  unfold sim
  apply congrArg (mixture (fullRaw B z (fullEquiv G H S L R t)))
  funext q
  have he' := CheckerEmbedding.late_decoded (N := N) (c := c) hn A κ π pad t.2 q
  have he'' := push_comp (decodeRecord (c := c) (n := n) pad) project ((correctedCentral N c A κ π).run p t.2 (arrayEquiv _ _ _ q))
  change push (project ∘ decodeRecord (c := c) (n := n) pad)
    ((correctedCentral N c A κ π).run p t.2 (arrayEquiv _ _ _ q)) = _
  rw [← he'',he',record_at N c n A κ π pad x₀ t q] <;> rfl

set_option synthInstance.maxSize 4096 in
theorem mean_sim_tv {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) :
    (∑ v : Full G H S L R, fullWeight A B ν v *
      tv (sim N c n A B κ π pad x₀ false v) (sim N c n A B κ π pad x₀ true v)) ≤
      tv (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
        ((correctedRounds N c π pad).trace (c+n)) false)
        (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
          ((correctedRounds N c π pad).trace (c+n)) true) := by
  have hv := seedLaw_law B (extraLaw_law (G := G) A hν hg) (by simp [Fintype.card_prod,hg,hh] : 0 < Fintype.card (G × H))
  rw [InputFamily.obs_tv _ _ _ hv]
  rw [← Equiv.sum_comp (fullEquiv G H S L R)
    (fun v => fullWeight A B ν v * tv (sim N c n A B κ π pad x₀ false v) (sim N c n A B κ π pad x₀ true v))]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [context_mass A B ν t]
  apply mul_le_mul_of_nonneg_left _ ((fullWeight_law A B hν hg hh).nonneg (fullEquiv G H S L R t))
  rw [← sim_at hn A B κ π pad x₀ false t,← sim_at hn A B κ π pad x₀ true t]
  exact tv_push _ _ _

set_option synthInstance.maxSize 4096 in
def parentExpand (G H S L R : Type) : Full G H S L R ≃ G × (Latent G H S L × R) where
  toFun v := (v.2.1,parentOf v)
  invFun v := (v.2.1.1,(v.1,(v.2.1.2.1,(v.2.1.2.2,v.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 4096 in
theorem parent_mix (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (i : Nat) (z : Bool) (v : Full G H S L R) :
    mixture ((family A B hg hh).raw z (parentOf v).1) (κ.run (π.trace i) (parentOf v).2) =
      mixture (fullRaw B z v) (comparison A κ (π.trace i) (v.1.1,v.2.2)) := by
  funext h
  unfold mixture comparison fullRaw plain
  rw [← Equiv.sum_comp (rawEquiv G H I J U V)]
  simp_rw [raw_relabel]
  simp only [Fintype.sum_prod_type (α₁ := G × H → U × V) (α₂ := G → I × J),mixture,Finset.mul_sum,mul_assoc]
  rfl

set_option synthInstance.maxSize 4096 in
theorem parent_marginal (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (z : Bool) (v : Full G H S L R) :
    push Prod.snd (truth c n A B κ π pad z v) =
      mixture ((family A B hg hh).raw z (parentOf v).1) (κ.run (π.trace (c+n)) (parentOf v).2) := by
  rw [parent_mix A B hg hh κ π (c+n) z v]
  unfold truth
  rw [push_mixture]
  apply congrArg (mixture (fullRaw B z v))
  funext q
  rw [truePair,push_comp]
  funext h
  simp only [push,Function.comp_apply,Prod.snd,groupOf]
  rw [Finset.sum_filter]
  simp

set_option synthInstance.maxSize 4096 in
theorem mean_true_tv (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    tv ((family A B hg hh).obs κ ν (π.trace (c+n)) false)
        ((family A B hg hh).obs κ ν (π.trace (c+n)) true) ≤
      ∑ v : Full G H S L R, fullWeight A B ν v *
        tv (truth c n A B κ π pad false v) (truth c n A B κ π pad true v) := by
  rw [InputFamily.obs_tv _ _ _ hν]
  let f := fun t : Latent G H S L × R => (family A B hg hh).context ν t *
    tv (mixture ((family A B hg hh).raw false t.1) (κ.run (π.trace (c+n)) t.2))
      (mixture ((family A B hg hh).raw true t.1) (κ.run (π.trace (c+n)) t.2))
  calc
    _ = ∑ v : G × (Latent G H S L × R), uniform G v.1 * f v.2 := by
      simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,(uniform_law hg).mass,one_mul]
      rfl
    _ = ∑ v : Full G H S L R, uniform G v.2.1 * f (parentOf v) :=
      (Equiv.sum_comp (parentExpand G H S L R) (fun v => uniform G v.1 * f v.2)).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [fullWeight_eq A B hg hh ν v]
      unfold f
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((uniform_law hg).nonneg _) (((family A B hg hh).context_law hν).nonneg _))
      rw [← parent_marginal c n A B hg hh κ π pad false v,← parent_marginal c n A B hg hh κ π pad true v]
      exact tv_push Prod.snd _ _

set_option synthInstance.maxSize 4096 in
theorem conclusion {N c n : Nat} (hN : 0 < N) (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (epsA epsB : ℝ)
    (hA : (∑ v : Full G H S L R, fullWeight A B ν v *
      (∑ q, fullRaw B false v q * gap A κ π c v q)) ≤ 2*epsA)
    (hB : tv (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
      ((correctedRounds N c π pad).trace (c+n)) false)
      (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
        ((correctedRounds N c π pad).trace (c+n)) true) ≤ epsB) :
    tv ((family A B hg hh).obs κ ν (π.trace (c+n)) false)
        ((family A B hg hh).obs κ ν (π.trace (c+n)) true) ≤ 2*epsA + epsB + 4*(1/(N:ℝ)) := by
  have hsim := (mean_sim_tv hn A B hg hh κ ν hν π pad x₀ (N := N) (c := c)).trans hB
  have hpoint (v : Full G H S L R) :
      tv (truth c n A B κ π pad false v) (truth c n A B κ π pad true v) ≤
        (∑ q, fullRaw B false v q * gap A κ π c v q) + 4*(1/(N:ℝ)) +
          tv (sim N c n A B κ π pad x₀ false v) (sim N c n A B κ π pad x₀ true v) :=
    SelectError.final_gap (truth_law c n A B κ π pad false v) (truth_law c n A B κ π pad true v)
      (sim_law N c n A B κ π pad x₀ false v) (sim_law N c n A B κ π pad x₀ true v)
      (dominates N c n hN A B κ π pad x₀ false v) (dominates N c n hN A B κ π pad x₀ true v)
      (conditional_loss N c n hN A B κ π pad x₀ v) le_rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
    mul_le_mul_of_nonneg_left (hpoint v) ((fullWeight_law A B hν hg hh).nonneg v)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,(fullWeight_law A B hν hg hh).mass,one_mul] at hs
  exact (mean_true_tv c n A B hg hh κ ν hν π pad).trans (by linarith)

end CheckerError
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding CheckerBudget
open Correction ChangeProtocol ChangeSampling ChangeLaw

namespace CheckerLate
variable {G H S L I J U V R X Z P C D E : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

set_option synthInstance.maxSize 4096 in
theorem late_info {c n m : Nat} (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (x₀ : H) (a₀ : X) (b₀ : Z) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν (π.trace (c+n)) ≤ M) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
        (centralLaw (2^m) c n A κ π pad x₀) ≤ 2*M + (8*m+64 : Nat) + 2 := by
  let w := groupWeight (G := G) (H := H) A B ν
  let μ := fun v : GroupContext G H S L R => bZero B v.2.2.2.1
  let K := centralLaw (L := L) (2^m) c n A κ π pad x₀
  have hw : IsLaw w := groupWeight_law (G := G) (H := H) A B hν hg
  have hm (v : GroupContext G H S L R) (i : G × H) : IsLaw (μ v i) := B.raw_law false _
  have hK : ∀ v q, IsLaw (K v q) := centralLaw_law (L := L) (2^m) c n A κ π pad x₀
  have he : jointCondInfo (productJoint w μ K) = condInfoBits w (fun v => prodMass (μ v)) K :=
    jointCondInfo_kernel w (fun v => prodMass (μ v)) K hw.nonneg (fun v => prodLaw (hm v)) hK
  have hb := late_joint_bound (c := c) (n := n) (m := m) A B hg hh κ ν hν π pad x₀ a₀ b₀ hM
  change jointCondInfo (productJoint w μ K) ≤ _ at hb
  change condInfoBits w (fun v => prodMass (μ v)) K ≤ _
  exact he.symm.le.trans hb

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 400000 in
theorem late_budget {c n m : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (x₀ : H) (a₀ : X) (b₀ : Z) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν (π.trace (c+n)) ≤ M) :
    B.budget (corrected (2^m) c A B κ π) (seedLaw B (extraLaw A ν))
        ((correctedRounds (2^m) c π pad).trace (c+n)) ≤
      (2*M + (8*m+64 : Nat) + 2) / Fintype.card H := by
  have hr := record_budget (N := 2^m) (c := c) (n := n) hn A B hg κ ν hν π pad x₀
  have hi := late_info (c := c) (n := n) (m := m) A B hg hh κ ν hν π pad x₀ a₀ b₀ hM
  exact le_trans hr (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ (Fintype.card H : ℝ)))

end CheckerLate
end
end Reach285
end

section

namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap
open SelectFamily CheckerEmbedding CheckerBudget CheckerLate CheckerError

namespace SelectFamily
variable {G H S L I J U V : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]

set_option synthInstance.maxSize 4096 in
def checkerBounds (G H : Type) [Fintype G] [Fintype H] (c m : Nat) (M : Nat → ℝ) (i : Nat) : ℝ :=
  if i ≤ c then M i / Fintype.card (G × H)
  else (2*M i + (8*m+64 : Nat) + 2) / Fintype.card H

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in

theorem lemma3_dyadic (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (u c r m : Nat) (hcr : c < r) (M : Nat → ℝ) (epsA epsB : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hB : Hu B (u+(8*m+64)) r (checkerBounds G H c m M) epsB) :
    Hu (family A B hg hh) u r M (2*epsA + epsB + 4*(1/((2^m : Nat):ℝ))) := by
  intro R X Z P C D E _ _ _ _ _ _ _ ν κ π hν hu hM
  classical
  let r₀ := Classical.choice hν.type_nonempty
  let s₀ := Classical.choice A.latent_law.type_nonempty
  let l₀ := Classical.choice B.latent_law.type_nonempty
  let i₀ := Classical.choice (A.left_law false s₀).type_nonempty
  let j₀ := Classical.choice (A.right_law false s₀).type_nonempty
  let u₀ := Classical.choice (B.left_law false l₀).type_nonempty
  let v₀ := Classical.choice (B.right_law false l₀).type_nonempty
  let a₀ := Classical.choice (κ.f_law r₀ (fun _ => i₀,fun _ => u₀)).type_nonempty
  let b₀ := Classical.choice (κ.g_law r₀ (fun _ => j₀,fun _ => v₀)).type_nonempty
  let x₀ := Classical.choice (Fintype.card_pos_iff.mp hh)
  let t₀ := π.trace 0 r₀ a₀ b₀
  let c₀ := π.short 0 r₀ t₀ a₀ b₀
  let pad := (c₀,π.sendA 0 r₀ t₀ c₀ a₀,π.sendB 0 r₀ t₀ c₀ b₀)
  let K := corrected (2^m) c A B κ π
  let Q := correctedRounds (G := G) (H := H) (S := S) (L := L) (2^m) c π pad
  let ω : CheckSeed G H S L R → ℝ := seedLaw B (extraLaw A ν)
  have hω : IsLaw ω := seedLaw_law B (extraLaw_law (G := G) A hν hg) (by simp [Fintype.card_prod,hg,hh])
  have hQ : ∀ i ≤ r, B.budget K ω (Q.trace i) ≤ checkerBounds G H c m M i := by
    intro i hir
    by_cases hic : i ≤ c
    · rw [checkerBounds,if_pos hic]
      exact (CheckerBudget.early_budget (N := 2^m) hic A B hg hh κ ν hν π pad).trans
        (div_le_div_of_nonneg_right (hM i hir) (by positivity))
    · rw [checkerBounds,if_neg hic]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : c ≤ i)
      exact CheckerLate.late_budget (m := m) (by omega : 0 < n) A B hg hh κ ν hν π pad x₀ a₀ b₀ (hM _ hir)
  have heps := hB _ _ _ _ _ _ _ ω K Q hω (ChangeProtocol.width (m := m) hu) hQ
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hcr.le
  exact CheckerError.conclusion (N := 2^m) (by positivity) (by omega : 0 < n) A B hg hh κ ν hν π pad x₀ epsA epsB
    (CheckerError.mean_gap A B hg hh κ ν hν π u c M epsA hA hu (fun i hi => hM i (by omega))) heps

end SelectFamily
end
end Reach285
end

section

namespace Reach285.RecGraph
noncomputable section
open OutputGap

variable {Θ I J I' J' R X Y Z T : Type}
  [Fintype Θ] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

omit [Fintype Θ] [Fintype J] [Fintype J'] [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem mixture_reindex (e : I ≃ I') (μ : I → ℝ) (K : I' → Y → ℝ) :
    mixture (fun i => μ (e.symm i)) K = mixture μ (fun i => K (e i)) := by
  funext y
  unfold mixture
  calc
    _ = ∑ i, μ (e.symm (e i))*K (e i) y :=
      (Equiv.sum_comp e (fun i => μ (e.symm i)*K i y)).symm
    _ = _ := by simp

omit [Fintype Θ] [Fintype J] [Fintype J'] [Fintype R] [Fintype X] [Fintype Z] [Fintype T] in
theorem info_reindex (e : I ≃ I') (μ : I → ℝ) (K : I' → Y → ℝ) :
    infoBits (fun i => μ (e.symm i)) K = infoBits μ (fun i => K (e i)) := by
  unfold infoBits
  rw [mixture_reindex e μ K]
  calc
    _ = ∑ i, μ (e.symm (e i))*klBits (K (e i)) (mixture μ (fun j => K (e j))) :=
      (Equiv.sum_comp e (fun i => μ (e.symm i)*klBits (K i) (mixture μ (fun j => K (e j))))).symm
    _ = _ := by simp

def pullKernels (e : I ≃ I') (f : J ≃ J') (κ : LocalKernels R I' J' X Z) :
    LocalKernels R I J X Z where
  f r i := κ.f r (e i)
  g r j := κ.g r (f j)
  f_law r i := κ.f_law r (e i)
  g_law r j := κ.g_law r (f j)

omit [Fintype Y] in
theorem relabel_budget (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J')
    (κ : LocalKernels R I' J' X Z) (ν : R → ℝ) (p : R → X → Z → T) :
    (relabelFamily D e f).budget κ ν p = D.budget (pullKernels e f κ) ν p := by
  unfold InputFamily.budget condInfoBits
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  exact info_reindex (Equiv.prodCongr e f) (D.raw false t.1) (κ.run p t.2)

omit [Fintype R] [Fintype Y] [Fintype T] in
theorem relabel_obs (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J')
    (κ : LocalKernels R I' J' X Z) (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    (relabelFamily D e f).obs κ ν p z = D.obs (pullKernels e f κ) ν p z := by
  funext x
  unfold InputFamily.obs tagged
  congr 1
  exact congrFun (mixture_reindex (Equiv.prodCongr e f) (D.raw z x.1.1) (κ.run p x.1.2)) x.2

omit [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem relabel_Hu (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J')
    {u r : Nat} {M : Nat → ℝ} {eps : ℝ} (h : Hu D u r M eps) :
    Hu (relabelFamily D e f) u r M eps := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  have hb (i : Nat) (hi : i ≤ r) := hM i hi
  simp_rw [relabel_budget] at hb
  rw [relabel_obs,relabel_obs]
  exact h R X Z P C A B ν (pullKernels e f κ) π hν hu hb

omit [Fintype I'] [Fintype J'] [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem Hu_error_mono (D : InputFamily Θ I J) {u r : Nat} {M : Nat → ℝ}
    {e e' : ℝ} (h : Hu D u r M e) (hle : e ≤ e') : Hu D u r M e' := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  exact (h R X Z P C A B ν κ π hν hu hM).trans hle

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section
open Geo OutputGap

theorem group_card0 : Fintype.card (Dir H0) = d H0 := digit_card 128 H0

theorem Ainfo_eq (M : Nat → ℝ) :
    Ainfo M = fun i => (M i / Fintype.card (Dir H0)) / Fintype.card (Fin candidates0) := by
  funext i
  simp only [Ainfo, group_card0, Fintype.card_fin, div_div]

theorem Binfo_eq (k : Nat) (s : Node) (M : Nat → ℝ) :
    Binfo k s M = SelectFamily.checkerBounds (Dir H0) (Fin candidates0)
      (Schedule.cut s.clock) (k^2) M := by
  funext i
  simp only [Binfo,SelectFamily.checkerBounds,Fintype.card_prod,group_card0,Fintype.card_fin,
    Nat.cast_mul,shortWidth,Ainfo]

def mesh (k : Nat) : ℝ := 1/((2^(k^2):Nat):ℝ)

def errorBudget (k : Nat) : Nat → ℝ
  | 0 => leafError k
  | n+1 => 3*errorBudget k n + 4*mesh k

theorem mesh_pos (k : Nat) : 0 < mesh k := by unfold mesh; positivity

theorem leafError_pos (k : Nat) : 0 < leafError k := by unfold leafError; positivity

theorem errorBudget_nonneg (k n : Nat) : 0 ≤ errorBudget k n := by
  induction n with
  | zero => exact (leafError_pos k).le
  | succ n ih =>
    change 0 ≤ 3*errorBudget k n+4*mesh k
    linarith [mesh_pos k]

theorem errorBudget_leaf (k n : Nat) : leafError k ≤ errorBudget k n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change leafError k ≤ 3*errorBudget k n+4*mesh k
    linarith [errorBudget_nonneg k n,mesh_pos k]

theorem Plan.leaf_hu {k : Nat} {s : Node} (hk : 1 ≤ k) (g : GoodNode k s)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (hm : PrefixOK k s M) :
    Hu (Base.family s.base) s.u s.clock.r M (errorBudget k (4*k-s.q)) := by
  have h := Base.lemma2_Hu_leaf (g.base_ge hk) s.u (s.clock.r-1) M
  have hr : s.clock.r-1+1 = s.clock.r := by have := g.valid.1; omega
  rw [hr] at h
  exact Hu_error_mono _ h ((leaf_error_bound g hk hs hm).trans (errorBudget_leaf _ _))

def FamilyHu {G : Type} [Fintype G] {t : Nat} (hg : 0 < Fintype.card G)
    (ht : 0 < t) (T : InputTree) (u r : Nat) (M : Nat → ℝ) (eps : ℝ) : Prop :=
  Hu (inputFamily hg ht T) u r M eps

set_option maxHeartbeats 300000 in
theorem family_fork_Hu {G : Type} [Fintype G] {t : Nat}
    (hg : 0 < Fintype.card G) (ht : 0 < t) (A B : InputTree)
    (u c r m : Nat) (hcr : c < r) (M : Nat → ℝ) (eps : ℝ)
    (ha : FamilyHu hg ht A u c (fun i => M i / Fintype.card G / Fintype.card (Fin t)) eps)
    (hb : FamilyHu hg ht B (u+(8*m+64)) r (SelectFamily.checkerBounds G (Fin t) c m M) eps) :
    FamilyHu hg ht (.fork A B) u r M (2*eps+eps+4*(1/((2^m:Nat):ℝ))) := by
  classical
  let DA := inputFamily hg ht A
  let DB := inputFamily hg ht B
  have hc : 0 < Fintype.card (Fin t) := by simpa only [Fintype.card_fin] using ht
  have ha' := OrFamily.lemma4 DA hc u c (fun i => M i / Fintype.card G) eps ha
  have h := SelectFamily.lemma3_dyadic (G := G) (H := Fin t)
    (OrFamily.family DA hc) DB hg hc u c r m hcr M eps eps ha' hb
  unfold FamilyHu
  rw [inputFamily]
  exact relabel_Hu _ (flatten t) (flatten t) h

theorem fork_Hu (k : Nat) (s : Node) (g : GoodNode k s) (hl : Schedule.live k s.clock)
    (A B : InputTree) (M : Nat → ℝ) (eps : ℝ)
    (ha : FamilyHu (dirCardPos H0_pos) candidates_pos A s.left.u s.left.clock.r (Ainfo M) eps)
    (hb : FamilyHu (dirCardPos H0_pos) candidates_pos B (s.right k).u (s.right k).clock.r (Binfo k s M) eps) :
    FamilyHu (dirCardPos H0_pos) candidates_pos (.fork A B) s.u s.clock.r M
      (3*eps+4*mesh k) := by
  classical
  rw [Ainfo_eq] at ha
  rw [Binfo_eq k s M] at hb
  have hcr := (Schedule.lemma9_shrink hl).2.1
  have h := family_fork_Hu (dirCardPos H0_pos) candidates_pos A B s.u
    (Schedule.cut s.clock) s.clock.r (k^2) hcr M eps ha hb
  have he : 2*eps+eps+4*(1/((2^(k^2):Nat):ℝ)) = 3*eps+4*mesh k := by unfold mesh; ring
  rw [he] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem Plan.hu {k : Nat} {s : Node} (hk : 1 ≤ k) (p : Plan k s)
    {M : Nat → ℝ} (hm : PrefixOK k s M) :
    FamilyHu (dirCardPos H0_pos) candidates_pos p.inputTree s.u s.clock.r M
      (errorBudget k (4*k-s.q)) := by
  induction p generalizing M with
  | @leaf s g hs =>
    exact Plan.leaf_hu hk g hs hm
  | @fork s g hl A B ihA ihB =>
    have ha := ihA (prefix_left g hl hm)
    have hb := ihB (prefix_right hk g hl hm)
    have hq := g.live_depth hl
    have he : 4*k-s.q = (4*k-(s.q+1))+1 := by omega
    rw [he]
    exact fork_Hu k s g hl A.inputTree B.inputTree M
      (errorBudget k (4*k-(s.q+1))) ha hb

theorem root_Hu (k : Nat) (hk : 1 ≤ k) :
    Hu (D H0_pos (rootTree k) candidates_pos) 0 (2^k) (rootInfo k) (errorBudget k (4*k)) := by
  have h := (rootPlan k).hu hk (root_info_ok k)
  delta rootTree
  simpa only [FamilyHu,D,Node.root,Schedule.root,Nat.sub_zero] using h

theorem errorBudget_closed (k n : Nat) :
    errorBudget k n + 2*mesh k = (3:ℝ)^n*(leafError k+2*mesh k) := by
  induction n with
  | zero => simp [errorBudget]
  | succ n ih =>
    change 3*errorBudget k n+4*mesh k+2*mesh k = 3^(n+1)*(leafError k+2*mesh k)
    calc
      _ = 3*(errorBudget k n+2*mesh k) := by ring
      _ = 3*((3:ℝ)^n*(leafError k+2*mesh k)) := congrArg (fun x : ℝ => 3*x) ih
      _ = _ := by rw [pow_succ]; ring

theorem errorBudget_upper (k n : Nat) :
    errorBudget k n ≤ (3:ℝ)^n*(leafError k+2*mesh k) := by
  have he := errorBudget_closed k n
  linarith [mesh_pos k]

end
end Reach285.RecGraph
end

section

namespace Reach285.RecGraph
noncomputable section

theorem mesh_eq (k : Nat) : mesh k = 1/(2:ℝ)^(k^2) := by
  rw [mesh,Nat.cast_pow,Nat.cast_ofNat]

theorem three_pow_bound (k : Nat) : (3:ℝ)^(4*k) ≤ (2:ℝ)^(8*k) := by
  calc
    _ ≤ (4:ℝ)^(4*k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by
      rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul]
      congr 1
      omega

theorem scaled_error {a b : Nat} {C : ℝ} (h : a+14 ≤ b)
    (hC : 12*C ≤ (2:ℝ)^14) :
    (2:ℝ)^a*(C/(2:ℝ)^b) ≤ 1/12 := by
  have hp := two_pow_pos a
  have hp' := two_pow_pos b
  have hh := two_pow_mono h
  rw [pow_add] at hh
  calc
    _ = ((2:ℝ)^a*C)/(2:ℝ)^b := by ring
    _ ≤ 1/12 := by
      apply (div_le_iff₀ hp').mpr
      have hm := mul_le_mul_of_nonneg_left hC hp.le
      linarith

theorem leaf_scaled (k : Nat) (hk : 1 ≤ k) :
    (2:ℝ)^(8*k)*leafError k ≤ 1/12 := by
  unfold leafError
  exact scaled_error (by omega) (by norm_num)

theorem mesh_scaled (k : Nat) (hk : 12 ≤ k) :
    (2:ℝ)^(8*k)*(2*mesh k) ≤ 1/12 := by
  rw [mesh_eq,show 2*(1/(2:ℝ)^(k^2)) = 2/(2:ℝ)^(k^2) by ring]
  have hh : 12*k ≤ k^2 := by simpa only [pow_two] using Nat.mul_le_mul_right k hk
  exact scaled_error (by omega) (by norm_num)

theorem root_error_small (k : Nat) (hk : 12 ≤ k) :
    errorBudget k (4*k) ≤ 1/6 := by
  have hn : 0 ≤ leafError k+2*mesh k :=
    add_nonneg (leafError_pos k).le (mul_nonneg (by norm_num) (mesh_pos k).le)
  calc
    _ ≤ (3:ℝ)^(4*k)*(leafError k+2*mesh k) := errorBudget_upper _ _
    _ ≤ (2:ℝ)^(8*k)*(leafError k+2*mesh k) :=
      mul_le_mul_of_nonneg_right (three_pow_bound k) hn
    _ = (2:ℝ)^(8*k)*leafError k + (2:ℝ)^(8*k)*(2*mesh k) := by ring
    _ ≤ 1/12+1/12 := add_le_add (leaf_scaled k (by omega)) (mesh_scaled k hk)
    _ = _ := by norm_num

theorem root_Hu_small (k : Nat) (hk : 12 ≤ k) :
    Hu (D H0_pos (rootTree k) candidates_pos) 0 (2^k) (rootInfo k) (1/6) :=
  Hu_error_mono _ (root_Hu k (by omega)) (root_error_small k hk)

end
end Reach285.RecGraph
end

section

namespace Reach250.Budget
open AtlasA Reach285 Reach285.RecGraph Reach250.Scaling Reach250.Fixed Reach250.Block
noncomputable section

theorem padded_records_fit (k W : Nat) (hk : 12 ≤ k) (hw : W+1 ≤ r k) :
    (2*width (L k) (r k) W+1)*r k ≤ N k*2^(8192*k) := by
  have hr : 8 ≤ r k := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 3 ≤ k by omega)
  have hp : 1 ≤ N k*(r k)^3 := Nat.mul_pos (N_pos k) (Nat.pow_pos (r_pos k))
  have hwidth : width (L k) (r k) W ≤ 2*(N k*(r k)^3) := by
    unfold width L
    calc
      _ ≤ r k*(2*r k)*(N k*r k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hw (by omega))
      _ = _ := by ring
  calc
    _ ≤ (4*(N k*(r k)^3)+1)*r k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (5*(N k*(r k)^3))*r k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (r k*(N k*(r k)^3))*r k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = N k*(r k)^5 := by ring
    _ ≤ N k*(r k)^8192 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (r_pos k) (by decide))
    _ = _ := by unfold r; rw [← pow_mul, Nat.mul_comm k 8192]

theorem eventual_parameters (B K c : Nat) :
    ∃ k₀, ∀ k ≥ k₀, 12 ≤ k ∧
      (∀ D ≤ 4*L k, K*(Nat.sqrt (n k)+D)*logSize (n k)^c ≤ T k) ∧
      B*logSize (n k)+1 ≤ r k := by
  have hlog : PolyBound (fun k => 786434*k+5) :=
    ((PolyBound.const 786434).mul PolyBound.linear).add (PolyBound.const 5)
  have htime : PolyBound (fun k => (32*K)*(786434*k+5)^c) :=
    (PolyBound.const _).mul (hlog.pow c)
  have hwidth : PolyBound (fun k => B*(786434*k+5)+1) :=
    ((PolyBound.const B).mul hlog).add (PolyBound.const 1)
  obtain ⟨a,ha⟩ := htime.eventually_le_two_pow
  obtain ⟨b,hb⟩ := hwidth.eventually_le_two_pow
  refine ⟨max 12 (max a b),?_⟩
  intro k hk
  refine ⟨by omega,?_,?_⟩
  · intro D hD
    apply time_fit k K c D hD
    rw [log_n]
    exact ha k (by omega)
  · rw [log_n]
    exact hb k (by omega)

variable {Θ I J R X Z : Type}
  [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z]
  (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)
  (ν : R → ℝ) (hν : IsLaw ν)
include hν

theorem budget_width {Y : Type} [Fintype Y] {w : Nat}
    (p : R → X → Z → Y) (hw : Fits Y w) :
    D.budget κ ν p ≤ (w : ℝ) := by
  unfold InputFamily.budget
  exact condInfoBits_le_width _ _ _
    (D.context_law hν).nonneg (D.context_law hν).mass
    (fun t => (D.raw_law false t.1).nonneg) (fun t => (D.raw_law false t.1).mass)
    (fun t u => (κ.run_law p t.2 u).nonneg) (fun t u => (κ.run_law p t.2 u).mass) hw

theorem block_budget (k W : Nat) (hk : 12 ≤ k) (hw : W+1 ≤ r k)
    (π : Rounds R X Z Unit Unit (LeftMsg (L k) (r k) W) (RightMsg (L k) (r k) W))
    (i : Nat) (hi : i ≤ r k) :
    D.budget κ ν (π.trace i) ≤ rootInfo k i := by
  have hb := budget_width D κ ν hν (π.trace i) (history_width (L k) (r k) W i)
  by_cases hzero : i = 0
  · subst i
    simpa [rootInfo] using hb
  · have hf := (Nat.mul_le_mul_left (2*width (L k) (r k) W+1) hi).trans
      (padded_records_fit k W hk hw)
    have hf' : (((2*width (L k) (r k) W+1)*i : Nat):ℝ) ≤
        ((N k:Nat):ℝ)*(2:ℝ)^(8192*k) := by exact_mod_cast hf
    exact hb.trans (by simpa [rootInfo,hzero,N,nRoot] using hf')

end
end Reach250.Budget
end

section

namespace Reach285
noncomputable section
open OutputGap

namespace Deterministic
open scoped Classical

def atom {Y : Type} (y : Y) : Y → ℝ := fun z => if y = z then 1 else 0

theorem atom_law {Y : Type} [Fintype Y] (y : Y) : IsLaw (atom y) := by
  constructor
  · intro z; unfold atom; split <;> norm_num
  · unfold atom
    simp [eq_comm]

theorem push_atom {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y) (x : X) :
    push f (atom x) = atom (f x) := by
  classical
  funext y
  unfold push atom
  rw [Finset.sum_filter]
  calc
    _ = ∑ z : X, if x = z then (if f x = y then (1:ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : x = z
      · subst z; simp
      · simp [h]
    _ = _ := by simp [eq_comm]

theorem atom_pair {X Z : Type} (x : X) (z : Z) :
    (fun u : X × Z => atom x u.1 * atom z u.2) = atom (x,z) := by
  funext u
  unfold atom
  rw [Prod.mk.injEq]
  by_cases h : x = u.1 <;> by_cases h' : z = u.2 <;> simp [h,h']

theorem rectLaw_atom {X Z T : Type} [Fintype X] [Fintype Z]
    (p : X → Z → T) (x : X) (z : Z) :
    rectLaw (atom x) (atom z) p = atom (p x z) := by
  classical
  rw [rectLaw_push,atom_pair,push_atom]

theorem push_tagged_snd {U V T : Type} [Fintype U] [Fintype V] [DecidableEq T]
    (f : V → T) (μ : U → ℝ) (K : U → V → ℝ) :
    push (fun w : U × V => f w.2) (tagged μ K) = mixture μ (fun u => push f (K u)) := by
  funext y
  simp only [push,Finset.sum_filter,Fintype.sum_prod_type,tagged,mixture,Finset.mul_sum,mul_ite,mul_zero]

end Deterministic
end
end Reach285
end

section

namespace Reach250.UniformBridge
open AtlasA Reach285 Reach285.RecGraph Reach285.OutputGap Reach285.Deterministic
open Reach285.ChildSampling
noncomputable section
open scoped Classical BigOperators

variable {Θ I J R Y : Type} [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype Y]

def seedKernel (R I J : Type) [Fintype I] [Fintype J] : LocalKernels R I J I J where
  f _ x := atom x
  g _ z := atom z
  f_law _ x := atom_law x
  g_law _ z := atom_law z

theorem seed_run (p : R → I → J → Y) (r : R) (u : I × J) :
    (seedKernel R I J).run p r u = atom (p r u.1 u.2) :=
  rectLaw_atom (p r) u.1 u.2

theorem seed_law_sum {U V : Type} [Fintype U] [DecidableEq V]
    (μ : U → ℝ) (f : U → R → V) (v : V) :
    law μ f v = ∑ x, μ x * (∑ seed : R, uniform R seed * atom (f x seed) v) := by
  unfold law
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (μ x * ·)
  simp only [uniform,atom,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem decode_obs (D : InputFamily Θ I J) (p : R → I → J → Y)
    (answer : Y → Bool) (z : Bool) :
    push (fun t : (Θ × R) × Y => answer t.2)
      (D.obs (seedKernel R I J) (uniform R) p z) =
    law (fun x : {x : Θ × I × J // 0 < fullLaw D z x} => fullLaw D z x.val)
      (fun x seed => answer (p seed x.val.2.1 x.val.2.2)) := by
  unfold InputFamily.obs
  rw [push_tagged_snd]
  simp_rw [push_mixture,seed_run,push_atom]
  funext b
  rw [seed_law_sum]
  let F := fun x : Θ × I × J => ∑ seed : R, uniform R seed * atom (answer (p seed x.2.1 x.2.2)) b
  change _ = ∑ x : {x : Θ × I × J // 0 < fullLaw D z x}, fullLaw D z x.val * F x.val
  rw [support_sum _ (fullLaw_law D z).nonneg F]
  unfold F mixture InputFamily.context fullLaw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro seed _
  ring

theorem countBound_prob {n T Q : Nat} (f : Table n T Q → Bool) (z : Bool)
    (E : Coins n → Prop) (h : CountBound T Q E ((2:ℚ)/3))
    (he : ∀ b, E (extend b) ↔ f b = z) :
    (7:ℝ)/12 < ((Finset.univ.filter fun b => f b = z).card : ℝ) /
      Fintype.card (Table n T Q) := by
  let e : {b : Table n T Q // E (extend b)} ≃ {b : Table n T Q // f b = z} :=
    { toFun := fun b => ⟨b.val,(he _).mp b.property⟩
      invFun := fun b => ⟨b.val,(he _).mpr b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold CountBound at h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card (α := Table n T Q),
      Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hr : (0:ℝ) < Fintype.card (Table n T Q) := by
    exact_mod_cast (Fintype.card_pos (α := Table n T Q))
  have h' : (2:ℝ)/3 * Fintype.card (Table n T Q) ≤
      ((Finset.univ.filter fun b => f b = z).card : ℝ) := by
    have he := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at he
    exact he
  apply (lt_div_iff₀ hr).mpr
  linarith

theorem obs_gap [Nonempty R] (D : InputFamily Θ I J) (p : R → I → J → Y)
    (answer : Y → Bool)
    (ok : ∀ (z : Bool) (x : {x : Θ × I × J // 0 < fullLaw D z x}),
      (7:ℝ)/12 < ((Finset.univ.filter fun seed => answer (p seed x.val.2.1 x.val.2.2) = z).card : ℝ) /
        Fintype.card R) :
    (1:ℝ)/6 < tv (D.obs (seedKernel R I J) (uniform R) p false)
      (D.obs (seedKernel R I J) (uniform R) p true) := by
  let f := fun z (x : {x : Θ × I × J // 0 < fullLaw D z x}) => fullLaw D z x.val
  let g := fun z (x : {x : Θ × I × J // 0 < fullLaw D z x}) (seed : R) =>
    answer (p seed x.val.2.1 x.val.2.2)
  have hm (z : Bool) : ∑ x, f z x = 1 := by
    have h := support_sum (fullLaw D z) (fullLaw_law D z).nonneg (fun _ => 1)
    simpa only [mul_one] using h.trans (by simpa only [mul_one] using (fullLaw_law D z).mass)
  have hlo := tv_gt_sixth (f false) (f true) (g false) (g true) id
    (fun x => x.property.le) (fun x => x.property.le) (hm false) (hm true) (ok false) (ok true)
  have hle := tv_push (fun t : (Θ × R) × Y => answer t.2)
    (D.obs (seedKernel R I J) (uniform R) p false) (D.obs (seedKernel R I J) (uniform R) p true)
  rw [decode_obs D p answer false,decode_obs D p answer true] at hle
  exact hlo.trans_le hle

end
end Reach250.UniformBridge
end

section

namespace Reach250.Root
open AtlasA Reach285 Reach285.RecGraph Reach250.Scaling Reach250.Shared Reach250.Block
open Reach250.UniformBridge Reach250.Budget Reach285.ChildSampling Reach285.OutputGap
noncomputable section

theorem root_contradiction (k : Nat) (hk : 12 ≤ k)
    (P : LocalProc) (W t : Nat) (ht : t ≤ T k) (hw : W+1 ≤ r k)
    (runs : ∀ a b, AtlasA.protocol P (rootNet k (by omega)) (rootInit k hk a b)
      (some W) t (1-1/(n k:ℚ)^3)
      (fun y => ∀ i, y i = bin (weightedDist (rootNet k (by omega)).g
        (rootWeight k (by omega) a b) (rootSSSPSource k (by omega)) i))) : False := by
  obtain ⟨Q,hQ⟩ := root_table k hk P W t ht runs
  let R := Table (n k) t Q
  let E := experiment k hk P W t Q
  let π := E.play
  have hm : Scaling.blocks k < r k := by have h := block_count k (by omega); omega
  let ans : Fixed.Hist (LeftMsg (L k) (r k) W) (RightMsg (L k) (r k) W) (r k) → Bool :=
    Experiment.answer hm
  let family := D H0_pos (rootTree k) candidates_pos
  let κ := seedKernel R (AliceRaw k) (BobRaw k)
  have hν : IsLaw (uniform R) := uniform_law (Fintype.card_pos (α := R))
  have hb : ∀ i ≤ r k, family.budget κ (uniform R) (π.trace i) ≤ rootInfo k i :=
    block_budget family κ (uniform R) hν k W hk hw π
  have htv := root_Hu_small k hk R (AliceRaw k) (BobRaw k) Unit Unit
    (LeftMsg (L k) (r k) W) (RightMsg (L k) (r k) W)
    (uniform R) κ π hν (by simp) hb
  have hgood (z : Bool) (x : Support H0_pos candidates_pos (rootTree k) z) :
      (7:ℝ)/12 < ((Finset.univ.filter fun seed : R =>
        ans (π.trace (r k) seed x.val.2.1 x.val.2.2) = z).card : ℝ) / Fintype.card R := by
    refine countBound_prob (fun seed : R => ans (π.trace (r k) seed x.val.2.1 x.val.2.2)) z (E := fun coins =>
      (localAt P (rootNet k (by omega)) (rootInit k hk x.val.2.1 x.val.2.2)
        (some W) coins (T k) (rootSSSPSink k (by omega))).answer =
        some (bin (rootTarget k)) ↔ z = true) (hQ z x) ?_
    intro seed
    have he := experiment_result k hk P W t Q seed x.val.2.1 x.val.2.2
    have hout : ans (π.trace (r k) seed x.val.2.1 x.val.2.2) = E.result seed x.val.2.1 x.val.2.2 :=
      E.answer_play hm seed x.val.2.1 x.val.2.2
    rw [hout,← he]
    cases z <;> simp [E]
  have hgap := obs_gap family (π.trace (r k)) ans hgood
  exact (not_lt_of_ge htv) hgap

theorem no_linear_weights : ¬ Reach250.AtLinearWeights := by
  rintro ⟨P,B,K,c,alg⟩
  obtain ⟨k,hk⟩ := eventual_parameters B K c
  obtain ⟨hk12,ht,hw⟩ := hk k le_rfl
  let t := rootTime k hk12 K c
  let W := B*logSize (n k)
  have hdiam : diameter (rootNet k (by omega)).g ≤ 4*L k :=
    Gadget.net_diameter (show 1 ≤ nRoot k from N_pos k) (r_pos k)
      (show L k = nRoot k*r k from rfl) (rootLayer k (by omega))
  have htime : t ≤ T k := ht _ hdiam
  apply root_contradiction k hk12 P W t htime hw
  intro a b
  obtain ⟨hs,hc,_,hweights⟩ := rootNet_legal k (by omega) a b
  exact alg (n k) (rootNet k (by omega)) Gadget.netId (rootWeight k (by omega) a b)
    (rootSSSPSource k (by omega)) (n_ge_two k) hs hc (id_succ_ok (n k)) hweights

end
end Reach250.Root

end

namespace Bridge

open AtlasA
open scoped Classical
noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem codeSplit {x y u v : Bits}
    (h : pack x ++ u = pack y ++ v) : x = y ∧ u = v := by
  have hle (x y u v : Bits) (h : pack x ++ u = pack y ++ v) : x.length ≤ y.length := by
    by_contra! hlt
    have e := congrArg (fun z : Bits => z[y.length]?) h
    simp [pack, List.append_assoc, List.getElem?_append, hlt] at e
  have len := Nat.le_antisymm (hle x y u v h) (hle y x v u h.symm)
  have h' : x ++ u = y ++ v := by
    simpa [pack, len, List.append_assoc] using h
  have hxy : x = y := by
    have e := congrArg (List.take x.length) h'
    simpa [List.take_append, ← len] using e
  exact ⟨hxy, List.append_cancel_left (hxy ▸ h')⟩

private theorem natListCode_inj : Function.Injective natListCode := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length h
      simp [natListCode, tuple, pack] at hlen
  | cons a as ih =>
    intro b h
    cases b with
    | nil =>
      have hlen := congrArg List.length h
      simp [natListCode, tuple, pack] at hlen
    | cons b bs =>
      change pack (bin a) ++ natListCode as = pack (bin b) ++ natListCode bs at h
      obtain ⟨e, es⟩ := codeSplit h
      rw [Reach250.bin_injective e, ih es]

private def stateDecode : Bits → List Nat := Function.invFun natListCode
private theorem decodeState (xs : List Nat) : stateDecode (natListCode xs) = xs :=
  Function.leftInverse_invFun natListCode_inj xs

private theorem firstBit (n : Nat) (xs : List Nat) :
    (natListCode (n :: xs)).head? = some true := by
  change (pack (bin n) ++ natListCode xs).head? = some true
  simp [pack, bin, List.replicate_succ, List.append_assoc]

private def msgDecode (xs : Bits) : Nat :=
  if xs = [] then 0 else Function.invFun bin xs

private theorem decodeMessage (x : Nat) : msgDecode (bin x) = x := by
  have hne : bin x ≠ [] := by
    intro h
    simpa [bin] using congrArg List.length h
  simpa [msgDecode, hne] using Function.leftInverse_invFun Reach250.bin_injective x

private def messages (W : Nat) (xs : List Nat) : List Bits :=
  xs.map fun x => bin (x % 2 ^ W)

private theorem messageRoundTrip {W : Nat} (hW : 0 < W) (xs : List Nat) (i : Nat) :
    msgDecode (capMessage (some W) ((messages W xs).getD i [])) =
      xs.getD i 0 % 2 ^ W := by
  simp only [messages, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : xs[i]? with
  | none => simp [capMessage, msgDecode]
  | some x =>
    simp only [Option.map_some, Option.getD_some, capMessage]
    rw [List.take_of_length_le, decodeMessage]
    simp only [bin, List.length_map, List.length_reverse, List.length_range]
    apply Nat.succ_le_of_lt
    by_cases hx : x % 2 ^ W = 0
    · simpa [hx] using hW
    · exact (Nat.log2_lt hx).2 (Nat.mod_lt _ (Nat.two_pow_pos _))

private def wrapReply (n B : Nat) (r : S_e_congest_sssp.Reply) : NodeReply :=
  ⟨false :: natListCode (n :: r.1), messages (B * logSize n) r.2.1, r.2.2.map bin⟩

private def liftRule (A : S_e_congest_sssp.Rule) (coins : Nat → Nat) (B : Nat) : LocalProc where
  act state incoming tape :=
    let saved := state.head? = some false
    let fields := stateDecode (if saved then state.tail else state)
    let n := fields.headD 0
    let input := if saved then fields.tail else fields
    wrapReply n B (A (input, incoming.map msgDecode, List.ofFn (fun j : Fin (coins n) => tape j)))

private def Simulation (n B : Nat) (a : NodeReply) (r : S_e_congest_sssp.Reply) : Prop :=
  (r.2.2 = none → a.state = false :: natListCode (n :: r.1)) ∧
  a.send = messages (B * logSize n) r.2.1 ∧ a.answer = r.2.2.map bin

private theorem sim_wrap (n B : Nat) (r : S_e_congest_sssp.Reply) :
    Simulation n B (wrapReply n B r) r := ⟨fun _ => rfl, rfl, rfl⟩

private def restrictTape {n : Nat} (T q : Nat) (tape : Coins n) :
    S_e_congest_sssp.Tapes n T q := fun t i j => tape t i j

private theorem restrict_bits {n T q : Nat} (tape : Coins n) (t : Nat) (i : Fin n) (ht : t ≤ T) :
    S_e_congest_sssp.bitsAt (restrictTape T q tape) t i =
      List.ofFn (fun j : Fin q => tape t i j) := by
  simp only [S_e_congest_sssp.bitsAt, dif_pos (Nat.lt_succ_of_le ht)]
  rfl

private theorem simulate {n T : Nat} (A : S_e_congest_sssp.Rule) (coins : Nat → Nat)
    {B : Nat} (hB : 0 < B) (N : Net n) (x : Fin n → List Nat)
    (hx : ∀ i, ∃ tail, x i = n :: tail) (tape : Coins n) :
    ∀ t ≤ T, ∀ i, Simulation n B
      (localAt (liftRule A coins B) N (fun i => natListCode (x i)) (some (B * logSize n)) tape t i)
      (S_e_congest_sssp.run A N.ports x (B * logSize n) (restrictTape T (coins n) tape) t i) := by
  have hW : 0 < B * logSize n := Nat.mul_pos hB (Nat.succ_pos _)
  intro t
  induction t with
  | zero =>
    intro ht i
    obtain ⟨xs, e⟩ := hx i
    rw [localAt, S_e_congest_sssp.run, restrict_bits tape 0 i ht, e]
    simpa [liftRule, firstBit, decodeState] using
      sim_wrap n B (A (n :: xs, [], List.ofFn (fun j : Fin (coins n) => tape 0 i j)))
  | succ t ih =>
    intro ht i
    have prev := ih (Nat.le_of_succ_le ht)
    let r := S_e_congest_sssp.run A N.ports x (B * logSize n) (restrictTape T (coins n) tape) t
    let a := localAt (liftRule A coins B) N (fun i => natListCode (x i)) (some (B * logSize n)) tape t
    have hprev (j : Fin n) : Simulation n B (a j) (r j) := prev j
    have hans := (hprev i).2.2
    change (a i).answer = (r i).2.2.map bin at hans
    rw [localAt, S_e_congest_sssp.run]
    change Simulation n B
      (match (a i).answer with
       | some d => ⟨[], [], some d⟩
       | none => (liftRule A coins B).act (a i).state
           ((N.ports i).map fun j => capMessage (some (B * logSize n))
             ((a j).send.getD ((N.ports j).idxOf i) [])) (tape (t+1) i))
      (match (r i).2.2 with
       | some d => ([], [], some d)
       | none => A ((r i).1, S_e_congest_sssp.inbox N.ports (B * logSize n) r i,
           S_e_congest_sssp.bitsAt (restrictTape T (coins n) tape) (t+1) i))
    rw [hans]
    cases he : (r i).2.2 with
    | some d => exact ⟨by simp, rfl, rfl⟩
    | none =>
      have hstate := (hprev i).1 he
      have hin : ((N.ports i).map fun j => capMessage (some (B * logSize n))
          ((a j).send.getD ((N.ports j).idxOf i) [])).map msgDecode =
          S_e_congest_sssp.inbox N.ports (B * logSize n) r i := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, (hprev j).2.1]
        exact messageRoundTrip hW _ _
      rw [restrict_bits tape (t+1) i ht]
      simp only [Option.map_none, liftRule, hstate, List.head?_cons, List.tail_cons, if_true,
        decodeState, List.headD_cons, hin]
      exact sim_wrap n B (A ((r i).1, S_e_congest_sssp.inbox N.ports (B * logSize n) r i,
          List.ofFn (fun j : Fin (coins n) => tape (t+1) i j)))

private theorem walk_iff {n : Nat} (N : Net n) (i j : Fin n) (xs : List (Fin n)) :
    AtlasA.walk N.g i j xs ↔ S_e_congest_sssp.Walk N.ports i j xs := by
  unfold AtlasA.walk S_e_congest_sssp.Walk
  exact and_congr Iff.rfl (List.IsChain.iff (fun a b => ((N.valid a).2 b).symm))

private theorem cost_eq {α β : Type} (f : α → α → β) (a : α) (xs : List α) :
    (a :: xs).zipWith f xs = (((a :: xs).zip xs).map fun (i,j) => f i j) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, ih]

private theorem distance_eq {n : Nat} (N : Net n) (w : S_e_congest_sssp.Weights n) (i j : Fin n) :
    weightedDist N.g w i j = S_e_congest_sssp.distance N.ports w i j := by
  unfold weightedDist S_e_congest_sssp.distance
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, walk_iff, cost_eq]
  constructor <;> rintro ⟨xs, h, hd⟩ <;> exact ⟨xs, h, hd.symm⟩

private theorem diameter_eq {n : Nat} (N : Net n) :
    AtlasA.diameter N.g = S_e_congest_sssp.diameter N.ports := by
  simp only [AtlasA.diameter, S_e_congest_sssp.diameter, AtlasA.distance, walk_iff]

private theorem valid_of_net {n : Nat} (N : Net n) (uid : Fin n → Nat)
    (w : S_e_congest_sssp.Weights n) (hs : simple N.g) (hc : connected N.g)
    (hi : idOK uid) (hw : weightsOK 1 N.g w) : S_e_congest_sssp.Valid 1 N.ports w uid := by
  refine ⟨hi.1, ?_, fun i j => ?_⟩
  · intro i
    refine ⟨(hi.2 i).1, (hi.2 i).2, (N.valid i).1, ?_, ?_⟩
    · intro hm
      have he := (N.valid i).2 i |>.mp hm
      rw [hs.1 i] at he
      contradiction
    · intro j hj
      have he := (N.valid i).2 j |>.mp hj
      have he' : N.g j i = true := (hs.2 j i).trans he
      exact ⟨(N.valid j).2 i |>.mpr he', hw i j he⟩
  · obtain ⟨xs, h⟩ := hc i j
    exact ⟨xs, (walk_iff N i j xs).1 h⟩

private theorem weightedInput_eq {n : Nat} (N : Net n) (uid : Fin n → Nat)
    (w : S_e_congest_sssp.Weights n) (s i : Fin n) :
    weightedInput N uid w [1, uid s] i = natListCode (S_e_congest_sssp.initial 1 N.ports w uid s i) :=
  rfl

private def extendTape {n T q : Nat} (ω : S_e_congest_sssp.Tapes n T q) : Coins n :=
  fun t i j => if h : t < T + 1 ∧ j < q then ω ⟨t,h.1⟩ i ⟨j,h.2⟩ else false

private theorem restrict_extend {n T q : Nat} (ω : S_e_congest_sssp.Tapes n T q) :
    restrictTape T q (extendTape ω) = ω := by
  funext t i j
  simp [restrictTape, extendTape, t.isLt, j.isLt]

private theorem good_count {α : Type} [Fintype α] (bad : α → Prop) {n : Nat}
    (hn : 0 < n) (hb : n ^ 3 * Nat.card {x // bad x} ≤ Nat.card α) :
    (1 - 1 / (n : ℚ)^3) * Nat.card α ≤ (Nat.card {x // ¬bad x} : ℚ) := by
  have hc := Fintype.card_subtype_compl bad
  have hle : Fintype.card {x // bad x} ≤ Fintype.card α := Fintype.card_subtype_le _
  have hnq : 0 < (n : ℚ)^3 := pow_pos (by exact_mod_cast hn) _
  simp only [Nat.card_eq_fintype_card] at hb ⊢
  rw [hc, Nat.cast_sub hle]
  have hh : (n : ℚ)^3 * (Fintype.card {x // bad x} : ℚ) ≤ (Fintype.card α : ℚ) := by
    exact_mod_cast hb
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  exact sub_le_sub_left ((le_div_iff₀ hnq).2 (by rwa [mul_comm])) _

private theorem protocol_bridge {n T B : Nat} (A : S_e_congest_sssp.Rule) (coins : Nat → Nat)
    (hB : 0 < B) (hn : 0 < n) (N : Net n) (x : Fin n → List Nat)
    (hx : ∀ i, ∃ tail, x i = n :: tail) (target : Fin n → Nat)
    (h : S_e_congest_sssp.Succeeds A N.ports x (B * logSize n) T (coins n) target) :
    protocol (liftRule A coins B) N (fun i => natListCode (x i)) (some (B * logSize n)) T
      (1 - 1 / (n : ℚ)^3) (fun y => ∀ i, y i = bin (target i)) := by
  let out (ω : S_e_congest_sssp.Tapes n T (coins n)) (i : Fin n) :=
    (S_e_congest_sssp.run A N.ports x (B * logSize n) ω T i).2.2
  let bad (ω : S_e_congest_sssp.Tapes n T (coins n)) := ∃ i, out ω i ≠ some (target i)
  let event := byRound (liftRule A coins B) N (fun i => natListCode (x i)) (some (B * logSize n)) T
    (fun y => ∀ i, y i = bin (target i))
  have sim (ω : Coins n) (i : Fin n) :=
    (simulate A coins hB N x hx ω T le_rfl i).2.2
  have hevent (ω : Coins n) : event ω ↔ ¬bad (restrictTape T (coins n) ω) := by
    simp only [bad, not_exists, not_not]
    constructor
    · rintro ⟨y, hy, hcorrect⟩ i
      have hs := sim ω i
      rw [hy i, hcorrect i] at hs
      cases he : out (restrictTape T (coins n) ω) i with
      | none =>
        change some (bin (target i)) = (out (restrictTape T (coins n) ω) i).map bin at hs
        simp [he] at hs
      | some d =>
        change some (bin (target i)) = (out (restrictTape T (coins n) ω) i).map bin at hs
        rw [he, Option.map_some, Option.some.injEq] at hs
        rw [Reach250.bin_injective hs]
    · intro good
      refine ⟨fun i => bin (target i), fun i => ?_, fun _ => rfl⟩
      have hs := sim ω i
      change _ = (out (restrictTape T (coins n) ω) i).map bin at hs
      rw [hs, good i]
      rfl
  refine ⟨?_, ?_⟩
  · intro ω
    choose d hd using h.1 (restrictTape T (coins n) ω)
    refine ⟨fun i => bin (d i), fun i => ?_, trivial⟩
    have hs := sim ω i
    change _ = (out (restrictTape T (coins n) ω) i).map bin at hs
    have hd' : out (restrictTape T (coins n) ω) i = some (d i) := hd i
    rw [hs, hd']
    rfl
  · change ∃ q, (∀ ω, event ω ↔ event (extendTape (restrictTape T q ω))) ∧
        (1 - 1 / (n : ℚ)^3) * Nat.card (S_e_congest_sssp.Tapes n T q) ≤
          (Nat.card {ω : S_e_congest_sssp.Tapes n T q // event (extendTape ω)} : ℚ)
    refine ⟨coins n, ?_, ?_⟩
    · intro ω
      exact (hevent ω).trans ((hevent _).trans (by rw [restrict_extend])).symm
    · have he (ω : S_e_congest_sssp.Tapes n T (coins n)) :
          event (extendTape ω) ↔ ¬bad ω :=
        (hevent _).trans (by rw [restrict_extend])
      rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
      exact good_count bad hn h.2

theorem refute (h : type_of% @OMA.S_e_congest_sssp.main) : False := by
  obtain ⟨A, coins, B, K, c, _, _, hB, _, alg⟩ := h 1 le_rfl
  apply Reach250.Root.no_linear_weights
  refine ⟨liftRule A coins B, B, K, c, ?_⟩
  intro n N uid w s hn hs hc hi hw
  simp only [weightedInput_eq, distance_eq, diameter_eq]
  exact protocol_bridge A coins hB (by omega) N _ (fun _ => ⟨_, rfl⟩) _
    (alg n N.ports w uid s hn (valid_of_net N uid w hs hc hi hw))

end

end Bridge

end OMA.P_e_congest_sssp

theorem OMA.disproof : ¬ (type_of% @OMA.S_e_congest_sssp.main) :=
  OMA.P_e_congest_sssp.Bridge.refute
