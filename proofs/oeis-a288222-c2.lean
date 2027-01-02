import OMAStatements.S_oeis_a288222_c2

open OMA.S_oeis_a288222_c2 Filter Topology
namespace OA288222
noncomputable section
abbrev D := Fin 5
def g (d : D) : List D := ![[1], [2], [0,3], [0,4], [0,2,3]] d
def G (l : List D) := l.flatMap g
def H (l : List D) := G (G (G l))
def code (d : D) := 1 :: List.replicate (d.val + 1) 0
def enc (l : List D) := l.flatMap code
def lead (d : D) : List ℕ := ![[0,1,0], [0,1,0,0], [0,1,0,1,0,0,0],
  [0,1,0,1,0,0,0,0], [0,1,0,1,0,0,0,1,0,0,0]] d

theorem lead_step (d : D) (q : List ℕ) :
    step (code d ++ 1 :: q) = lead d ++ step (1 :: q) := by
  fin_cases d <;> rfl

theorem lead_enc (d : D) : lead d ++ [0] = 0 :: enc (g d) := by
  fin_cases d <;> rfl

theorem enc_head (l : List D) (q : List ℕ) :
    ∃ s, enc l ++ 1 :: 0 :: q = 1 :: s := by
  cases l <;> exact ⟨_, rfl⟩

theorem step_enc (l : List D) (q : List ℕ) :
    step (enc l ++ 1 :: 0 :: q) = 0 :: (enc (G l) ++ 1 :: 0 :: step q) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [show G (d :: l) = g d ++ G l from rfl]
    have he : enc (g d ++ G l) = enc (g d) ++ enc (G l) := by simp [enc]
    rw [he]
    change step ((code d ++ enc l) ++ 1 :: 0 :: q) =
      0 :: ((enc (g d) ++ enc (G l)) ++ 1 :: 0 :: step q)
    rw [List.append_assoc]
    obtain ⟨s, hs⟩ := enc_head l q
    rw [hs, lead_step, ← hs, ih]
    calc
      _ = (lead d ++ [0]) ++ (enc (G l) ++ 1 :: 0 :: step q) := by
        simp [List.append_assoc]
      _ = _ := by rw [lead_enc]; simp [List.append_assoc]

def words : ℕ → List D
  | 0 => []
  | n+1 => 3 :: H (words n)

def P {α : Type} (p l : List α) : Prop := ∃ s, l = p ++ s

theorem pcons {α : Type} (x : α) (l : List α) (F : List α → Prop) :
    (∀ p, P p (x :: l) → F p) ↔ F [] ∧ ∀ p, P p l → F (x :: p) := by
  constructor
  · intro h
    exact ⟨h [] ⟨_, rfl⟩, fun p ⟨s, hs⟩ => h _ ⟨s, congrArg (x :: ·) hs⟩⟩
  · rintro ⟨h, ht⟩ p ⟨s, hs⟩
    cases p with
    | nil => exact h
    | cons y p =>
      obtain ⟨rfl, he⟩ := List.cons.inj hs
      exact ht _ ⟨s, he⟩

theorem pnil {α : Type} (F : List α → Prop) :
    (∀ p, P p [] → F p) ↔ F [] := by
  constructor
  · exact fun h => h [] ⟨[], rfl⟩
  · rintro h p ⟨s, hs⟩
    cases p with
    | nil => exact h
    | cons x p => cases hs

theorem ptrans {α : Type} {p q l : List α} (hp : P p q) (hq : P q l) : P p l := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  exact ⟨s ++ t, List.append_assoc ..⟩

theorem hap (p s : List D) : H (p ++ s) = H p ++ H s := by simp [H, G]
theorem eap (p s : List D) : enc (p ++ s) = enc p ++ enc s := by simp [enc]
theorem words_more (n : ℕ) : P (words n) (words (n+1)) := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨H s, ?_⟩
    change 3 :: H (words (n+1)) = (3 :: H (words n)) ++ H s
    rw [hs, hap]
    rfl

theorem words_mono {n k : ℕ} (h : n ≤ k) : P (words n) (words k) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step h ih => exact ptrans ih (words_more _)

theorem hlen (l : List D) : l.length ≤ (H l).length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    rw [show H (d :: l) = H [d] ++ H l from hap [d] l, List.length_append]
    change l.length + 1 ≤ (H [d]).length + (H l).length
    have hd : 1 ≤ (H [d]).length := by fin_cases d <;> decide
    omega

theorem words_len (n : ℕ) : n ≤ (words n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n + 1 ≤ (H (words n)).length + 1
    exact Nat.succ_le_succ (ih.trans (hlen _))

theorem iter_words (k : ℕ) : ∃ q, iter (3*k+1) = enc (words k) ++ 1 :: 0 :: q := by
  induction k with
  | zero => exact ⟨[0,0], rfl⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨step (step (step q)), ?_⟩
    have hi : 3*(k+1)+1 = (3*k+1)+1+1+1 := by omega
    rw [hi, iter, iter, iter, hq, step_enc]
    change step (step (0 :: (enc (G (words k)) ++ 1 :: 0 :: step q))) = _
    obtain ⟨s, hs⟩ := enc_head (G (words k)) (step q)
    have hs' : step (0 :: (enc (G (words k)) ++ 1 :: 0 :: step q)) =
        0 :: step (enc (G (words k)) ++ 1 :: 0 :: step q) := by rw [hs]; rfl
    rw [hs', step_enc]
    change [1,0,0,0] ++ step (enc (G (G (words k))) ++ 1 :: 0 :: step (step q)) = _
    rw [step_enc]
    rfl

def r : ℝ := (Real.sqrt 5 - 1) / 2
theorem req : r^2 + r = 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold r
  nlinarith

theorem rlo : 0.618 < r := by
  have h := req
  have hn : 0 ≤ r := by
    unfold r
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  by_contra! he
  nlinarith [sq_nonneg (r - 0.618)]

theorem rhi : r < 0.619 := by
  have h := req
  by_contra! he
  nlinarith [sq_nonneg (r - 0.619)]

theorem m_eq : m = 3 + r := by unfold m r; ring

def w (d : D) : ℝ := m - (code d).length
def u (d : D) : ℝ := ![r, r-1, 2*r-1, 2*r-2, 3*r-2] d
def S (f : D → ℝ) (l : List D) := (l.map f).sum
theorem sap (f : D → ℝ) (l t : List D) : S f (l ++ t) = S f l + S f t := by simp [S]
theorem wg (l : List D) : S w (G l) = S u l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change S w (g d ++ G l) = u d + S u l
    rw [sap, ih]
    congr 1
    fin_cases d <;> norm_num [S, g, w, u, m_eq, code, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

theorem ug (l : List D) : S u (G l) = -r * S u l := by
  induction l with
  | nil => simp [G, S]
  | cons d l ih =>
    change S u (g d ++ G l) = -r * (u d + S u l)
    rw [sap, ih]
    have hd : S u (g d) = -r * u d := by
      have h := req
      have hu2 : (![r, r-1, 2*r-1, 2*r-2, 3*r-2] : D → ℝ) 2 = 2*r-1 := rfl
      have hu3 : (![r, r-1, 2*r-1, 2*r-2, 3*r-2] : D → ℝ) 3 = 2*r-2 := rfl
      have hu4 : (![r, r-1, 2*r-1, 2*r-2, 3*r-2] : D → ℝ) 4 = 3*r-2 := rfl
      fin_cases d <;>
        norm_num [S, g, u, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        (try simp only [hu2, hu3, hu4]) <;> nlinarith
    rw [hd]; ring

theorem wh (l : List D) : S w (H l) = r^2 * S u l := by unfold H; rw [wg, ug, ug]; ring
theorem uh (l : List D) : S u (H l) = -(r^3) * S u l := by unfold H; rw [ug, ug, ug]; ring

theorem residual (d : D) (p : List D) (hp : P p (H [d])) :
    -0.529 ≤ S w p ∧ S w p ≤ 2.238 ∧ -0.383 ≤ S u p ∧ S u p ≤ 0.810 := by
  let R := fun p : List D =>
    -0.529 ≤ S w p ∧ S w p ≤ 2.238 ∧ -0.383 ≤ S u p ∧ S u p ≤ 0.810
  change R p
  suffices h :
      (∀ p, P p [0,3] → R p) ∧
      (∀ p, P p [1,0,4] → R p) ∧
      (∀ p, P p [2,1,0,2,3] → R p) ∧
      (∀ p, P p [2,1,0,3,0,4] → R p) ∧
      (∀ p, P p [2,1,0,4,1,0,2,3] → R p) by
    fin_cases d
    · exact h.1 p hp
    · exact h.2.1 p hp
    · exact h.2.2.1 p hp
    · exact h.2.2.2.1 p hp
    · exact h.2.2.2.2 p hp
  have hl := rlo
  have hh := rhi
  simp only [pcons, pnil, R]
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show u 0 = r from rfl, show u 1 = r-1 from rfl, show u 2 = 2*r-1 from rfl,
    show u 3 = 2*r-2 from rfl, show u 4 = 3*r-2 from rfl]
  norm_num [w, m_eq, code]
  (repeat' apply And.intro) <;> linarith

theorem cut {α : Type} (p l t : List α) (h : P p (l ++ t)) :
    P p l ∨ ∃ q, p = l ++ q ∧ P q t := by
  induction l generalizing p with
  | nil => exact Or.inr ⟨p, rfl, h⟩
  | cons x l ih =>
    cases p with
    | nil => exact Or.inl ⟨_, rfl⟩
    | cons y p =>
      obtain ⟨s, hs⟩ := h
      obtain ⟨rfl, he⟩ := List.cons.inj hs
      rcases ih p ⟨s, he⟩ with ⟨s, hs⟩ | ⟨q, rfl, hq⟩
      · exact Or.inl ⟨s, congrArg (x :: ·) hs⟩
      · exact Or.inr ⟨q, rfl, hq⟩

theorem cutH (l p : List D) (h : P p (H l)) :
    ∃ a b d, P a l ∧ P b (H [d]) ∧ p = H a ++ b := by
  induction l generalizing p with
  | nil =>
    obtain ⟨s, hs⟩ := h
    cases p with
    | nil => exact ⟨[], [], 0, ⟨[], rfl⟩, ⟨_, rfl⟩, rfl⟩
    | cons x p => cases hs
  | cons x l ih =>
    rw [show x :: l = [x] ++ l from rfl, hap] at h
    rcases cut p (H [x]) (H l) h with h | ⟨q, rfl, hq⟩
    · exact ⟨[], p, x, ⟨_, rfl⟩, h, rfl⟩
    · obtain ⟨a,b,d,⟨s,hs⟩,hb,rfl⟩ := ih q hq
      exact ⟨x::a,b,d,⟨s,congrArg (x :: ·) hs⟩,hb,
        by rw [show x :: a = [x] ++ a from rfl, hap, List.append_assoc]⟩

theorem bounds (k : ℕ) (p : List D) (hp : P p (words k)) :
    -1.3 ≤ S u p ∧ S u p ≤ 0.37 ∧ 1-m < S w p ∧ S w p < 1 := by
  have hl := rlo
  have hh := rhi
  have hr : 0 ≤ r := by linarith
  have h2 : r^2 ≤ 0.384 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hh.le)]
  have h3 : r^3 ≤ 0.238 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h2)]
  induction k generalizing p with
  | zero =>
    have he := (pnil (fun p : List D => p = [])).2 rfl p hp
    subst p
    simp only [S, List.map_nil, List.sum_nil, m_eq]
    exact ⟨by norm_num, by norm_num, by linarith, by norm_num⟩
  | succ k ih =>
    cases p with
    | nil =>
      simp only [S, List.map_nil, List.sum_nil, m_eq]
      exact ⟨by norm_num, by norm_num, by linarith, by norm_num⟩
    | cons x p =>
      obtain ⟨s, hs⟩ := hp
      change 3 :: H (words k) = x :: (p ++ s) at hs
      obtain ⟨rfl, ht⟩ := List.cons.inj hs
      obtain ⟨a,b,d,ha,hb,rfl⟩ := cutH _ _ ⟨s,ht⟩
      obtain ⟨al,ah,_,_⟩ := ih a ha
      obtain ⟨bl,bh,cl,ch⟩ := residual d b hb
      have h2n : 0 ≤ r^2 := sq_nonneg _
      have h3n : 0 ≤ r^3 := pow_nonneg hr _
      have hul := mul_le_mul_of_nonneg_left al h3n
      have huh := mul_le_mul_of_nonneg_left ah h3n
      have hwl := mul_le_mul_of_nonneg_left al h2n
      have hwh := mul_le_mul_of_nonneg_left ah h2n
      change -1.3 ≤ u 3 + S u (H a ++ b) ∧ u 3 + S u (H a ++ b) ≤ 0.37 ∧
        1-m < w 3 + S w (H a ++ b) ∧ w 3 + S w (H a ++ b) < 1
      rw [sap, sap, uh, wh]
      rw [show u 3 = 2*r-2 from rfl]
      norm_num [w, code, m_eq]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem enc_count (l : List D) : (enc l).count 1 = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change (code d ++ enc l).count 1 = l.length + 1
    rw [List.count_append, ih]
    have hd : (code d).count 1 = 1 := by fin_cases d <;> decide
    omega

theorem enc_weight (l : List D) : S w l = (l.length : ℝ)*m - (enc l).length := by
  induction l with
  | nil => simp [S, enc]
  | cons d l ih =>
    change w d + S w l = ((l.length+1 : ℕ) : ℝ)*m - ((code d ++ enc l).length : ℝ)
    rw [ih, List.length_append]
    push_cast
    unfold w
    ring

def pref (n : ℕ) := (words n).take n
theorem pref_len (n : ℕ) : (pref n).length = n := by simp [pref, Nat.min_eq_left (words_len n)]
theorem pref_p (n : ℕ) : P (pref n) (words n) := ⟨(words n).drop n, (List.take_append_drop n _).symm⟩
def a (n : ℕ) := (enc (pref (n-1))).length + 1

theorem pos_mul (n : ℕ) : 0 < ((n+1 : ℕ) : ℝ)*m - a (n+1) ∧
    ((n+1 : ℕ) : ℝ)*m - a (n+1) < m := by
  obtain ⟨_,_,hl,hh⟩ := bounds n (pref n) (pref_p n)
  rw [enc_weight, pref_len] at hl hh
  simp only [a, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

theorem err (n : ℕ) (hn : 1 ≤ n) : 0 < m - (a n : ℝ)/n ∧
    m - (a n : ℝ)/n ≤ m-1 ∧ m - (a n : ℝ)/n < m/n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨hl, hh⟩ := pos_mul n
    have hp : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    have ha : n+1 ≤ a (n+1) := by
      change n+1 ≤ (enc (pref n)).length+1
      have hcount := List.count_le_length (a := 1) (l := enc (pref n))
      rw [enc_count, pref_len] at hcount
      omega
    have hratio : 1 ≤ (a (n+1) : ℝ)/((n+1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ hp).2
      simpa using (show ((n+1 : ℕ) : ℝ) ≤ a (n+1) by exact_mod_cast ha)
    have heq : m - (a (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) =
        (((n+1 : ℕ) : ℝ)*m - a (n+1)) / ((n+1 : ℕ) : ℝ) := by
      field_simp [hp.ne']
      <;> ring
    exact ⟨heq ▸ div_pos hl hp, by linarith,
      heq ▸ (div_lt_div_iff_of_pos_right hp).2 hh⟩

end
end OA288222

open OA288222 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288222_c2.main := by
  refine ⟨a, ?_, rfl, ?_, ?_, err⟩
  · intro n
    refine ⟨enc (pref n), by rw [enc_count, pref_len], rfl, ?_⟩
    intro k hk
    obtain ⟨s, hs⟩ := ptrans (pref_p n) (words_mono hk)
    obtain ⟨q, hq⟩ := iter_words k
    obtain ⟨t, ht⟩ := enc_head s q
    exact ⟨t, by rw [hq, hs, eap, List.append_assoc, ht]⟩
  · rw [m_eq]
    constructor <;> linarith [rlo, rhi]
  · have h0 : Tendsto (fun n : ℕ => m / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul m
    have he : Tendsto (fun n : ℕ => m - (a n : ℝ) / n) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      · filter_upwards [eventually_ge_atTop 1] with n hn using (err n hn).1.le
      · filter_upwards [eventually_ge_atTop 1] with n hn using (err n hn).2.2.le
    have hm : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
    simpa using hm.sub he
