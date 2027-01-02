import OMAStatements.S_mo_435262_c2

open OMA.S_mo_435262_c2

namespace OMA.P_mo_435262_c2

/-- natural number coordinate of a column code -/
def wN (n : ℕ) (c : Code) (j : ℕ) : ℕ :=
  (cond (Nat.beq (j + 1) (splitCol n c).1.val) 1 0) + (cond (Nat.beq (j + 1) (splitCol n c).2.val) 1 0)

def nz (L : List Code) : List Code := L.filter (fun c => !(Nat.beq c.val 0))

def full (p n : ℕ) (L : List Code) : Bool :=
  (List.range n).all fun j => Nat.beq ((L.map (fun c => wN n c j)).sum % p) 0

def chk0 (p n : ℕ) : List Code → Bool
  | [] => true
  | [a, b] => (Nat.beq p 2 && Nat.beq a.val b.val) || full p n [a, b]
  | M => full p n M

def chk (p n : ℕ) (L : List Code) : Bool := chk0 p n (nz L)

def sub (p : ℕ) (L M : List Code) : List Code := L ++ (List.replicate (p - 1) M).flatten

def sp (n : ℕ) (c : Code) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (wN n c i.val) i

section
variable {n : ℕ} {K : Type} [Field K]

def sem (L : List Code) : V n K := (L.map col).sum

theorem sem_nil : (sem [] : V n K) = 0 := rfl
theorem sem_cons (c : Code) (L : List Code) : (sem (c :: L) : V n K) = col c + sem L := by
  simp [sem]
theorem sem_one (c : Code) : (sem [c] : V n K) = col c := by simp [sem]
theorem sem_append (L M : List Code) : (sem (L ++ M) : V n K) = sem L + sem M := by
  simp [sem]

theorem col_apply (c : Code) (j : Fin n) : (col c : V n K) j = (wN n c j.val : K) := by
  have h : ∀ d : Code, (unitCol d : V n K) j = ((cond (Nat.beq (j.val + 1) d.val) 1 0 : ℕ) : K) := by
    intro d
    unfold unitCol
    by_cases h : j.val + 1 = d.val
    · rw [if_pos h, h, Nat.beq_refl]; simp
    · rw [if_neg h]
      have : Nat.beq (j.val + 1) d.val = false := by
        cases hb : Nat.beq (j.val + 1) d.val
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      rw [this]; simp
  unfold col wN
  rw [Pi.add_apply, h, h, Nat.cast_add]

theorem col_zero : (col 0 : V n K) = 0 := by
  have h : (unitCol 0 : V n K) = 0 := by
    funext j; simp [unitCol]
  simp [col, splitCol, h]

theorem sem_apply (L : List Code) (j : Fin n) :
    (sem L : V n K) j = (((L.map (fun c => wN n c j.val)).sum : ℕ) : K) := by
  induction L with
  | nil => simp [sem]
  | cons c L ih => rw [sem_cons, Pi.add_apply, ih, col_apply]; simp

theorem sem_nz (L : List Code) : (sem (nz L) : V n K) = sem L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    unfold nz at ih ⊢
    rw [List.filter_cons]
    split_ifs with h
    · rw [sem_cons, ih, sem_cons]
    · have hc : c = 0 := by
        have : Nat.beq c.val 0 = true := by simpa using h
        exact Fin.ext (Nat.eq_of_beq_eq_true this)
      rw [ih, sem_cons, hc, col_zero, zero_add]

variable {p : ℕ} [CharP K p]

theorem sem_full {L : List Code} (h : full p n L = true) : (sem L : V n K) = 0 := by
  funext j
  rw [sem_apply, Pi.zero_apply, CharP.cast_eq_zero_iff K p]
  have h2 := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)

theorem sem_chk {L : List Code} (h : chk p n L = true) : (sem L : V n K) = 0 := by
  rw [← sem_nz]
  unfold chk at h
  revert h
  generalize nz L = M
  intro h
  unfold chk0 at h
  split at h
  · rfl
  · rename_i a b
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · rw [Bool.and_eq_true] at h
      have hp := Nat.eq_of_beq_eq_true h.1
      have hab : a = b := Fin.ext (Nat.eq_of_beq_eq_true h.2)
      subst hab
      subst hp
      have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
      funext j
      simp only [sem_cons, sem_nil, Pi.add_apply, Pi.zero_apply, add_zero]
      rw [← two_mul, h2, zero_mul]
    · exact sem_full h
  · exact sem_full h

theorem sem_rep (m : ℕ) (M : List Code) :
    (sem (List.replicate m M).flatten : V n K) = (m : K) • sem M := by
  induction m with
  | zero => simp [sem_nil]
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, sem_append, ih]; push_cast; module

theorem sem_sub [hp : Fact p.Prime] {L M : List Code} (h : chk p n (sub p L M) = true) :
    (sem L : V n K) = sem M := by
  have h1 := sem_chk (K := K) h
  rw [sub, sem_append, sem_rep, Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero K p] at h1
  have h2 : (sem L : V n K) - sem M = 0 := by
    rw [← h1]; push_cast; module
  exact sub_eq_zero.mp h2

theorem col_idx (hn : n ≤ 26) (i j : Fin n) :
    (col (idx i) : V n K) j = if j = i then 1 else 0 := by
  have hv : (idx i : Code).val = i.val + 1 := by
    have := i.isLt
    simp only [idx, Fin.ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hs : splitCol n (idx i) = (idx i, 0) := by
    unfold splitCol
    rw [if_pos (by rw [hv]; exact i.isLt)]
  unfold col
  rw [hs, Pi.add_apply]
  unfold unitCol
  rw [hv]
  by_cases h : j = i
  · subst h; simp
  · have h1 : ¬ (j.val = i.val) := fun h' => h (Fin.ext h')
    simp [h, h1]

theorem expand (hn : n ≤ 26) (x : V n K) : x = ∑ i, x i • (col (idx i) : V n K) := by
  funext j
  simp [Finset.sum_apply, col_idx hn]

theorem lin_ext (hn : n ≤ 26) (f g : V n K →ₗ[K] V n K)
    (h : ∀ i : Fin n, f (col (idx i)) = g (col (idx i))) (x : V n K) : f x = g x := by
  rw [expand hn x]
  simp only [map_sum, map_smul, h]

def mkL (F : Code → Code) : V n K →ₗ[K] V n K :=
  ∑ i : Fin n, (LinearMap.proj i : V n K →ₗ[K] K).smulRight (col (F (idx i)))

theorem mkL_apply (F : Code → Code) (x : V n K) :
    mkL F x = ∑ i : Fin n, x i • (col (F (idx i)) : V n K) := by
  simp [mkL, LinearMap.sum_apply]

theorem mkL_idx (hn : n ≤ 26) (F : Code → Code) (i : Fin n) :
    (mkL F (col (idx i)) : V n K) = col (F (idx i)) := by
  rw [mkL_apply]
  simp [col_idx hn]

def bb (T : Code → Code → Code) : V n K →ₗ[K] V n K →ₗ[K] V n K :=
  ∑ i : Fin n, (LinearMap.proj i : V n K →ₗ[K] K).smulRight (mkL (T (idx i)))

theorem bb_apply (T : Code → Code → Code) (x y : V n K) :
    bb T x y = ∑ i : Fin n, x i • (mkL (T (idx i)) y : V n K) := by
  simp [bb, LinearMap.sum_apply]

theorem bb_idx (hn : n ≤ 26) (T : Code → Code → Code) (i : Fin n) (y : V n K) :
    bb T (col (idx i)) y = mkL (T (idx i)) y := by
  rw [bb_apply]
  simp [col_idx hn]

theorem map_sp (f : V n K →ₗ[K] V n K) (F : Code → Code)
    (hf : ∀ i : Fin n, f (col (idx i)) = col (F (idx i))) (L : List (Fin n)) :
    f (sem (L.map idx)) = sem (L.map fun i => F (idx i)) := by
  induction L with
  | nil => simp [sem_nil]
  | cons i L ih => simp only [List.map_cons, sem_cons, map_add, hf, ih]

theorem map_code [Fact p.Prime] (f : V n K →ₗ[K] V n K) (F : Code → Code)
    (hf : ∀ i : Fin n, f (col (idx i)) = col (F (idx i))) (c : Code)
    (hs : chk p n (sub p [c] ((sp n c).map idx)) = true)
    (hF : chk p n (sub p [F c] ((sp n c).map fun i => F (idx i))) = true) :
    f (col c) = col (F c) := by
  have h1 := sem_sub (K := K) hs
  have h2 := sem_sub (K := K) hF
  rw [sem_one] at h1 h2
  rw [h1, map_sp f F hf, h2]
end

/-- the finite checks -/
structure Good (p n r : ℕ) (D : Pinning r) (T : Code → Code → Code) (L Q : Fin r → Code → Code) :
    Prop where
  hn : n ≤ 26
  lin : ∀ a c, D.lin a c = L a c
  quad : ∀ a c, D.quad a c = Q a c
  spl : ∀ c, chk p n (sub p [c] ((sp n c).map idx)) = true
  hL : ∀ a c, chk p n (sub p [L a c] ((sp n c).map fun i => L a (idx i))) = true
  hQ : ∀ a c, chk p n (sub p [Q a c] ((sp n c).map fun i => Q a (idx i))) = true
  hR : ∀ c d, chk p n (sub p [T c d] ((sp n d).map fun i => T c (idx i))) = true
  hT : ∀ c d, chk p n (sub p [T c d] ((sp n c).map fun i => T (idx i) d)) = true
  alt : ∀ i : Fin n, T (idx i) (idx i) = 0
  anti : ∀ i j : Fin n, chk p n [T (idx i) (idx j), T (idx j) (idx i)] = true
  jac : ∀ i j k : Fin n, chk p n [T (idx i) (T (idx j) (idx k)), T (idx j) (T (idx k) (idx i)),
    T (idx k) (T (idx i) (idx j))] = true
  short : ∀ a, D.shortVec a ≠ 0 → ∀ i : Fin n, T (D.shortVec a) (idx i) = L a (idx i)
  sq : ∀ a c, chk p n (sub p [L a (L a c)] [Q a c, Q a c]) = true
  com : ∀ a c, chk p n (sub p [L a (Q a c)] [Q a (L a c)]) = true
  qq : ∀ a c, chk p n [Q a (Q a c)] = true
  i1 : ∀ a, ∀ i j : Fin n, chk p n (sub p [L a (T (idx i) (idx j))]
    [T (L a (idx i)) (idx j), T (idx i) (L a (idx j))]) = true
  i2 : ∀ a, ∀ i j : Fin n, chk p n (sub p [Q a (T (idx i) (idx j))]
    [T (Q a (idx i)) (idx j), T (idx i) (Q a (idx j)), T (L a (idx i)) (L a (idx j))]) = true
  i3 : ∀ a, ∀ i j : Fin n, chk p n [T (Q a (idx i)) (L a (idx j)), T (L a (idx i)) (Q a (idx j))] = true
  i4 : ∀ a, ∀ i j : Fin n, chk p n [T (Q a (idx i)) (Q a (idx j))] = true

def actL {r : ℕ} (L Q : Fin r → Code → Code) (w : List (Fin r)) (M : List Code) : List Code :=
  w.foldr (fun a M => nz (M.flatMap fun c => [c, L a c, Q a c])) M

def Ok (p n : ℕ) {r : ℕ} (L Q : Fin r → Code → Code) (w : List (Fin r)) : Prop :=
  ∀ i : Fin n, chk p n (sub p (actL L Q w [idx i]) (actL L Q (w.map oppositeNode) [idx i])) = true

inductive Der (p n : ℕ) {r : ℕ} (D : Pinning r) (T : Code → Code → Code) (L Q : Fin r → Code → Code) :
    List Code → Prop
  | init (a : Fin r) (h : D.shortVec a ≠ 0) : Der p n D T L Q [D.shortVec a]
  | act (w : List (Fin r)) (hw : Ok p n L Q w) (M N : List Code) (hM : Der p n D T L Q M)
      (h : chk p n (sub p (actL L Q w M) N) = true) : Der p n D T L Q N
  | brk (M M' N : List Code) (hM : Der p n D T L Q M) (hM' : Der p n D T L Q M')
      (h : chk p n (sub p (M.flatMap fun c => M'.map (T c)) N) = true) : Der p n D T L Q N
  | add (M M' N : List Code) (hM : Der p n D T L Q M) (hM' : Der p n D T L Q M')
      (h : chk p n (sub p (M ++ M') N) = true) : Der p n D T L Q N

section
variable {p n r : ℕ} [hp : Fact p.Prime] {D : Pinning r} {T : Code → Code → Code}
  {L Q : Fin r → Code → Code} (G : Good p n r D T L Q) {K : Type} [Field K] [CharP K p]
include G

theorem bb_code (c d : Code) : bb T (col c : V n K) (col d) = col (T c d) := by
  have h1 : ∀ i : Fin n, bb T (col (idx i) : V n K) (col d) = col (T (idx i) d) := by
    intro i
    rw [bb_idx G.hn]
    exact map_code (p := p) _ _ (mkL_idx G.hn _) d (G.spl d) (G.hR (idx i) d)
  exact map_code (p := p) ((bb T).flip (col d)) (fun c => T c d) h1 c (G.spl c) (G.hT c d)

theorem L_code (a : Fin r) (c : Code) : (mkL (L a) (col c) : V n K) = col (L a c) :=
  map_code (p := p) _ _ (mkL_idx G.hn _) c (G.spl c) (G.hL a c)

theorem Q_code (a : Fin r) (c : Code) : (mkL (Q a) (col c) : V n K) = col (Q a c) :=
  map_code (p := p) _ _ (mkL_idx G.hn _) c (G.spl c) (G.hQ a c)

theorem bb_alt (x : V n K) : bb T x x = 0 := by
  have h0 : bb T x x = ∑ i, ∑ j, (x i * x j) • (col (T (idx i) (idx j)) : V n K) := by
    rw [bb_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mkL_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  rw [h0]
  let g : Fin n → Fin n → V n K :=
    fun i j => if i < j then (x i * x j) • (col (T (idx i) (idx j)) : V n K) else 0
  have hf : ∀ i j, (x i * x j) • (col (T (idx i) (idx j)) : V n K) = g i j - g j i := by
    intro i j
    simp only [g]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), sub_zero]
    · subst h; simp [G.alt, col_zero]
    · have h3 := sem_chk (K := K) (G.anti i j)
      rw [sem_cons, sem_one] at h3
      rw [if_neg (not_lt.mpr h.le), if_pos h, eq_neg_of_add_eq_zero_left h3, mul_comm (x i)]
      module
  simp only [hf, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

theorem bb_jac (x y z : V n K) :
    bb T x (bb T y z) + bb T y (bb T z x) + bb T z (bb T x y) = 0 := by
  have s0 : ∀ i j k : Fin n, bb T (col (idx i) : V n K) (bb T (col (idx j)) (col (idx k)))
      + bb T (col (idx j)) (bb T (col (idx k)) (col (idx i)))
      + bb T (col (idx k)) (bb T (col (idx i)) (col (idx j))) = 0 := by
    intro i j k
    simp only [bb_code G]
    have h := sem_chk (K := K) (G.jac i j k)
    rw [sem_cons, sem_cons, sem_one] at h
    rw [add_assoc]; exact h
  have s1 : ∀ (x : V n K) (j k : Fin n), bb T x (bb T (col (idx j)) (col (idx k)))
      + bb T (col (idx j)) (bb T (col (idx k)) x)
      + bb T (col (idx k)) (bb T x (col (idx j))) = 0 := fun x j k =>
    lin_ext G.hn ((bb T).flip (bb T (col (idx j)) (col (idx k)))
      + bb T (col (idx j)) ∘ₗ bb T (col (idx k))
      + bb T (col (idx k)) ∘ₗ (bb T).flip (col (idx j))) 0 (fun i => s0 i j k) x
  have s2 : ∀ (x y : V n K) (k : Fin n), bb T x (bb T y (col (idx k)))
      + bb T y (bb T (col (idx k)) x) + bb T (col (idx k)) (bb T x y) = 0 := fun x y k =>
    lin_ext G.hn (bb T x ∘ₗ (bb T).flip (col (idx k)) + (bb T).flip (bb T (col (idx k)) x)
      + bb T (col (idx k)) ∘ₗ bb T x) 0 (fun j => s1 x j k) y
  exact lin_ext G.hn (bb T x ∘ₗ bb T y + bb T y ∘ₗ (bb T).flip x + (bb T).flip (bb T x y)) 0
    (fun k => s2 x y k) z

omit G hp in
def rl (L Q : Fin r → Code → Code) (a : Fin r) (t : K) : V n K →ₗ[K] V n K :=
  LinearMap.id + t • mkL (L a) + t ^ 2 • mkL (Q a)

theorem rl_code (a : Fin r) (t : K) (c : Code) :
    (rl L Q a t (col c) : V n K) = col c + t • col (L a c) + t ^ 2 • col (Q a c) := by
  simp [rl, L_code G, Q_code G]

theorem rl_inv (a : Fin r) (t : K) :
    (rl L Q a t : V n K →ₗ[K] V n K) ∘ₗ rl L Q a (-t) = LinearMap.id := by
  refine LinearMap.ext fun x => lin_ext G.hn _ _ (fun i => ?_) x
  have h1 := sem_sub (K := K) (G.sq a (idx i))
  have h2 := sem_sub (K := K) (G.com a (idx i))
  have h3 := sem_chk (K := K) (G.qq a (idx i))
  simp only [sem_cons, sem_nil, add_zero] at h1 h2 h3
  rw [LinearMap.comp_apply, rl_code G, map_add, map_add, map_smul, map_smul, rl_code G, rl_code G,
    rl_code G, h1, h2, h3, LinearMap.id_apply]
  module

def re (a : Fin r) (t : K) : V n K ≃ₗ[K] V n K :=
  LinearEquiv.ofLinear (rl L Q a t) (rl L Q a (-t)) (rl_inv G a t)
    (by have := rl_inv (K := K) G a (-t); rwa [neg_neg] at this)

theorem re_apply (a : Fin r) (t : K) (x : V n K) : re G a t x = rl L Q a t x := rfl

theorem re_root (a : Fin r) (t : K) : rootMatrix D a t (re G a t : V n K ≃ₗ[K] V n K) := by
  intro i
  rw [re_apply, rl_code G, G.lin, G.quad]

theorem root_inv (a : Fin r) (t : K) (g : V n K ≃ₗ[K] V n K) (hg : rootMatrix D a t g) (x y : V n K) :
    g (bb T x y) = bb T (g x) (g y) := by
  have hr : ∀ x, g x = rl L Q a t x := lin_ext G.hn g.toLinearMap _ fun i => by
    have := hg i
    rw [G.lin, G.quad] at this
    rw [rl_code G]; exact this
  have s0 : ∀ i j : Fin n, rl L Q a t (bb T (col (idx i) : V n K) (col (idx j)))
      = bb T (rl L Q a t (col (idx i))) (rl L Q a t (col (idx j))) := by
    intro i j
    have h1 := sem_sub (K := K) (G.i1 a i j)
    have h2 := sem_sub (K := K) (G.i2 a i j)
    have h3 := sem_chk (K := K) (G.i3 a i j)
    have h4 := sem_chk (K := K) (G.i4 a i j)
    simp only [sem_cons, sem_nil, add_zero] at h1 h2 h3 h4
    simp only [bb_code G, rl_code G, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [h1, h2, h4, eq_neg_of_add_eq_zero_left h3]
    module
  have s1 : ∀ (x : V n K) (j : Fin n), rl L Q a t (bb T x (col (idx j)))
      = bb T (rl L Q a t x) (rl L Q a t (col (idx j))) := fun x j =>
    lin_ext G.hn (rl L Q a t ∘ₗ (bb T).flip (col (idx j)))
      ((bb T).flip (rl L Q a t (col (idx j))) ∘ₗ rl L Q a t) (fun i => s0 i j) x
  simp only [hr]
  exact lin_ext G.hn (rl L Q a t ∘ₗ bb T x) (bb T (rl L Q a t x) ∘ₗ rl L Q a t) (fun j => s1 x j) y

theorem closure_inv (z : (V n K ≃ₗ[K] V n K) × (V n K ≃ₗ[K] V n K))
    (hz : z ∈ Subgroup.closure (graphGenerators p D)) :
    ∀ x y, z.1 (bb T x y) = bb T (z.1 x) (z.1 y) := by
  induction hz using Subgroup.closure_induction with
  | mem z h => obtain ⟨a, t, h1, _⟩ := h; exact root_inv G a t z.1 h1
  | one => intro x y; rfl
  | mul z w _ _ hz hw =>
    intro x y
    change z.1 (w.1 _) = bb T (z.1 (w.1 x)) (z.1 (w.1 y))
    rw [hw, hz]
  | inv z _ hz =>
    intro x y
    change z.1.symm _ = bb T (z.1.symm x) (z.1.symm y)
    rw [LinearEquiv.symm_apply_eq, hz, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def gw (K : Type) [Field K] [CharP K p] (w : List (Fin r)) : V n K ≃ₗ[K] V n K :=
  (w.map fun a => re G a (1 : K)).prod

theorem gw_sem (w : List (Fin r)) (M : List Code) :
    gw G K w (sem M) = sem (actL L Q w M) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 : gw G K (a :: w) (sem M) = re G a (1 : K) (gw G K w (sem M)) := by
      simp [gw]
    rw [h1, ih, re_apply]
    change _ = sem (nz ((actL L Q w M).flatMap fun c => [c, L a c, Q a c]))
    rw [sem_nz]
    generalize actL L Q w M = N
    induction N with
    | nil => simp [sem_nil]
    | cons c N ihN =>
      rw [sem_cons, map_add, ihN, rl_code G, List.flatMap_cons, sem_append]
      simp only [sem_cons, sem_nil]
      module

theorem gw_mem (w : List (Fin r)) :
    (gw G K w, gw G K (w.map oppositeNode)) ∈ Subgroup.closure (graphGenerators p D) := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons a w ih =>
    have h1 : (gw G K (a :: w), gw G K ((a :: w).map oppositeNode))
        = (re G a (1 : K), re G (oppositeNode a) (1 : K)) * (gw G K w, gw G K (w.map oppositeNode)) := by
      simp [gw]
    rw [h1]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, 1, re_root G a 1, ?_⟩) ih
    rw [one_pow, ite_self]
    exact re_root G (oppositeNode a) 1

theorem gw_twisted (k : ℕ) (w : List (Fin r)) (hw : Ok p n L Q w) :
    twisted p k D (gw G K w) := by
  refine ⟨gw G K (w.map oppositeNode), gw_mem G w, fun x => ?_⟩
  have hφ : ∀ y : K, y ^ (p ^ (k + 1)) = iterateFrobenius K p (k + 1) y := fun y =>
    (iterateFrobenius_def p (k + 1) y).symm
  simp only [hφ]
  generalize iterateFrobenius K p (k + 1) = φ
  have he : ∀ i : Fin n, gw G K (w.map oppositeNode) (col (idx i)) = gw G K w (col (idx i)) := by
    intro i
    rw [← sem_one, gw_sem G, gw_sem G]
    exact (sem_sub (hw i)).symm
  have hs : ∀ (i j : Fin n), φ (gw G K w (col (idx i)) j) = gw G K w (col (idx i)) j := by
    intro i j
    rw [← sem_one, gw_sem G, sem_apply, map_natCast]
  rw [expand G.hn (fun i => φ (x i))]
  simp only [map_sum, map_smul, he]
  funext j
  conv_rhs => rw [expand G.hn x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, hs]

theorem bb_sem (M N : List Code) :
    bb T (sem M : V n K) (sem N) = sem (M.flatMap fun c => N.map (T c)) := by
  have h1 : ∀ (c : Code) (N : List Code), bb T (col c : V n K) (sem N) = sem (N.map (T c)) := by
    intro c N
    induction N with
    | nil => simp [sem_nil]
    | cons d N ih => rw [sem_cons, map_add, ih, bb_code G, List.map_cons, sem_cons]
  induction M with
  | nil => simp [sem_nil]
  | cons c M ih => rw [sem_cons, map_add, LinearMap.add_apply, ih, h1, List.flatMap_cons, sem_append]

theorem der_mem (k : ℕ) (W : Submodule K (V n K))
    (h0 : ∀ a, D.shortVec a ≠ 0 → col (D.shortVec a) ∈ W)
    (h1 : ∀ g : V n K ≃ₗ[K] V n K, twisted p k D g → ∀ x ∈ W, g x ∈ W)
    (h2 : ∀ x ∈ W, ∀ y ∈ W, bb T x y ∈ W) (M : List Code) (hM : Der p n D T L Q M) :
    sem M ∈ W := by
  induction hM with
  | init a h => rw [sem_one]; exact h0 a h
  | act w hw M N _ h ih => rw [← sem_sub h, ← gw_sem G]; exact h1 _ (gw_twisted G k w hw) _ ih
  | brk M M' N _ _ h ih ih' => rw [← sem_sub h, ← bb_sem G]; exact h2 _ ih _ ih'
  | add M M' N _ _ h ih ih' => rw [← sem_sub h, sem_append]; exact W.add_mem ih ih'

theorem assoc_of (k : ℕ) (hD : ∀ i : Fin n, Der p n D T L Q [idx i])
    (hne : ∃ i j l : Fin n, wN n (T (idx i) (idx j)) l.val = 1) : associated K n p k D := by
  refine ⟨bb T, ?_, bb_alt G, bb_jac G, ?_, ?_, ?_⟩
  · obtain ⟨i, j, l, h⟩ := hne
    refine ⟨col (idx i), col (idx j), fun h0 => ?_⟩
    rw [bb_code G] at h0
    have h1 := congrFun h0 l
    rw [col_apply, h] at h1
    simp at h1
  · intro a ha i
    rw [bb_code G, G.short a ha, G.lin]
  · rintro g ⟨h, hg, _⟩
    exact closure_inv G (g, h) hg
  · intro W h0 h1 h2
    rw [eq_top_iff]
    intro x _
    rw [expand G.hn x]
    refine W.sum_mem fun i _ => W.smul_mem _ ?_
    rw [← sem_one]
    exact der_mem G k W h0 h1 h2 _ (hD i)
end

def tab (N : ℕ) (a b : ℕ) : Code := Fin.ofNat 28 (Nat.shiftRight N (5 * (28 * a + b)) % 32)

def T5 (c d : Code) : Code := tab 618326003682761335151256302549117975087842568821863498357238681712865875354891262483617237660995241446098272540041404914593440046956618025411923726031843378012389793333248000 c.val d.val
def L5 (a : Fin 4) (c : Code) : Code := tab 443627151059330377532546269462893392549840117240012324457708075126781456139705357031287371737048510217975584540065590105647683244032 a.val c.val
def Q5 (a : Fin 4) (c : Code) : Code := tab 354901720847464302026037015570314714039870056756033525080080191655736755533603234154297721790081774417814138146958947204227242393600 a.val c.val

theorem good5 : Good 2 5 4 pin5 T5 L5 Q5 where
  hn := by norm_num
  lin := by decide +kernel
  quad := by decide +kernel
  spl := by decide +kernel
  hL := by decide +kernel
  hQ := by decide +kernel
  hR := by decide +kernel
  hT := by decide +kernel
  alt := by decide +kernel
  anti := by decide +kernel
  jac := by decide +kernel
  short := by decide +kernel
  sq := by decide +kernel
  com := by decide +kernel
  qq := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel

theorem ok5_0 : Ok 2 5 L5 Q5 [0, 2, 0, 2] := by
  unfold Ok; decide +kernel

theorem ok5_1 : Ok 2 5 L5 Q5 [1, 3, 1, 3] := by
  unfold Ok; decide +kernel

theorem der5 (i : Fin 5) : Der 2 5 pin5 T5 L5 Q5 [idx i] := by
  have h0 : Der 2 5 pin5 T5 L5 Q5 [3] := .init 2 (by decide)
  have h1 : Der 2 5 pin5 T5 L5 Q5 [4] := .init 3 (by decide)
  have h2 : Der 2 5 pin5 T5 L5 Q5 [2, 3] := .act _ ok5_1 _ _ h0 (by decide +kernel)
  have h3 : Der 2 5 pin5 T5 L5 Q5 [1, 4] := .act _ ok5_0 _ _ h1 (by decide +kernel)
  have h4 : Der 2 5 pin5 T5 L5 Q5 [5] := .brk _ _ _ h1 h0 (by decide +kernel)
  have c0_0 : Der 2 5 pin5 T5 L5 Q5 [1] := .add _ _ _ h1 h3 (by decide +kernel)
  have b0 : Der 2 5 pin5 T5 L5 Q5 [1] := c0_0
  have c1_0 : Der 2 5 pin5 T5 L5 Q5 [2] := .add _ _ _ h0 h2 (by decide +kernel)
  have b1 : Der 2 5 pin5 T5 L5 Q5 [2] := c1_0
  have b2 : Der 2 5 pin5 T5 L5 Q5 [3] := h0
  have b3 : Der 2 5 pin5 T5 L5 Q5 [4] := h1
  have b4 : Der 2 5 pin5 T5 L5 Q5 [5] := h4
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4

def T7 (c d : Code) : Code := tab 23733133601630053407786697886271284015190190608342519804599462555435667643408566006783021220210264780947340053095843689683450556064648278221678938112972569774259501865834319034464552029776057513379022262594954133111982734090346839072311560219804380156794211712465856759765490317956734300039057500768774537503561997623371122648779719626944030213887600204416724682694904485003122298888703539170959457520839048978514687038026943695335034852783239295961410596513281461105472855247301782484137882906392939631095592048554259718755248812846480235379960038813046343084407266906953311634055278876028161658542665869819904 c.val d.val
def L7 (a : Fin 4) (c : Code) : Code := tab 488535356663114114315289908725721339424776178264549494340332829759712678064993893581002632953775459706495498348017638731849604961126916420933632 a.val c.val
def Q7 (a : Fin 4) (c : Code) : Code := tab 16857450949703183403530062283785686766275547612220227584 a.val c.val

theorem good7 : Good 3 7 4 pin7 T7 L7 Q7 where
  hn := by norm_num
  lin := by decide +kernel
  quad := by decide +kernel
  spl := by decide +kernel
  hL := by decide +kernel
  hQ := by decide +kernel
  hR := by decide +kernel
  hT := by decide +kernel
  alt := by decide +kernel
  anti := by decide +kernel
  jac := by decide +kernel
  short := by decide +kernel
  sq := by decide +kernel
  com := by decide +kernel
  qq := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel

theorem ok7_0 : Ok 3 7 L7 Q7 [1, 3, 1, 3, 1, 3] := by
  unfold Ok; decide +kernel

theorem ok7_1 : Ok 3 7 L7 Q7 [0, 2, 0, 2, 0, 2] := by
  unfold Ok; decide +kernel

theorem der7 (i : Fin 7) : Der 3 7 pin7 T7 L7 Q7 [idx i] := by
  have h0 : Der 3 7 pin7 T7 L7 Q7 [1] := .init 0 (by decide)
  have h1 : Der 3 7 pin7 T7 L7 Q7 [4, 4] := .act [] (by unfold Ok; decide +kernel) _ _ (.init 1 (by decide)) (by decide +kernel)
  have h2 : Der 3 7 pin7 T7 L7 Q7 [1, 5] := .act _ ok7_0 _ _ h0 (by decide +kernel)
  have h3 : Der 3 7 pin7 T7 L7 Q7 [2, 4, 4] := .act _ ok7_1 _ _ h1 (by decide +kernel)
  have h4 : Der 3 7 pin7 T7 L7 Q7 [7, 7] := .brk _ _ _ h1 h0 (by decide +kernel)
  have h5 : Der 3 7 pin7 T7 L7 Q7 [1, 1, 5, 6, 6] := .act _ ok7_1 _ _ h2 (by decide +kernel)
  have h6 : Der 3 7 pin7 T7 L7 Q7 [3, 7] := .brk _ _ _ h2 h1 (by decide +kernel)
  have b0 : Der 3 7 pin7 T7 L7 Q7 [1] := h0
  have c1_0 : Der 3 7 pin7 T7 L7 Q7 [4] := .add _ _ _ h1 h1 (by decide +kernel)
  have c1_1 : Der 3 7 pin7 T7 L7 Q7 [2] := .add _ _ _ c1_0 h3 (by decide +kernel)
  have b1 : Der 3 7 pin7 T7 L7 Q7 [2] := c1_1
  have c2_0 : Der 3 7 pin7 T7 L7 Q7 [3] := .add _ _ _ h4 h6 (by decide +kernel)
  have b2 : Der 3 7 pin7 T7 L7 Q7 [3] := c2_0
  have c3_0 : Der 3 7 pin7 T7 L7 Q7 [4] := .add _ _ _ h1 h1 (by decide +kernel)
  have b3 : Der 3 7 pin7 T7 L7 Q7 [4] := c3_0
  have c4_0 : Der 3 7 pin7 T7 L7 Q7 [1, 1] := .add _ _ _ h0 h0 (by decide +kernel)
  have c4_1 : Der 3 7 pin7 T7 L7 Q7 [5] := .add _ _ _ c4_0 h2 (by decide +kernel)
  have b4 : Der 3 7 pin7 T7 L7 Q7 [5] := c4_1
  have c5_0 : Der 3 7 pin7 T7 L7 Q7 [1, 1, 5] := .add _ _ _ h0 h2 (by decide +kernel)
  have c5_1 : Der 3 7 pin7 T7 L7 Q7 [1, 5, 5, 6, 6] := .add _ _ _ c5_0 h5 (by decide +kernel)
  have c5_2 : Der 3 7 pin7 T7 L7 Q7 [6] := .add _ _ _ c5_1 h5 (by decide +kernel)
  have b5 : Der 3 7 pin7 T7 L7 Q7 [6] := c5_2
  have c6_0 : Der 3 7 pin7 T7 L7 Q7 [7] := .add _ _ _ h4 h4 (by decide +kernel)
  have b6 : Der 3 7 pin7 T7 L7 Q7 [7] := c6_0
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6

def T26 (c d : Code) : Code := tab 155888849750453182256628976351611127057296151182019061852018124526025880881093052875235969184707857925591601770909910619159743977304315770995778266561656815190634306056199963038681688477867014406771015023327248621031020660005589530819296850300990487634959058116281986652940407656147463435866827200984661121107894933089976128065363973239032977679604751832208550721717252176242404217309526268688009434648520068609721055638761855221201150380624678320146173341876043357670815141369347470344321181223942510473151362434377270150918149605925816258140892605114011982882944917333128684637378673648012778354106189587419879289773945685141860540350762941647537490087468682336155037023881545385635511094149430860286075056399289072516560832402821852464330028199955178832798785128534743225910710537927024838308463339963205967809841784047820784793578115708559940646183897540138389807486556110667717199644145606644160822768855404266651969926877255919989218629307858278765968662733633472657773134778054246133805999785937227324959616833394206516674085267784265991326398924827987124531230013222045838087512807920315890199065928320071956006606816802967354817426496237072767525832359936 c.val d.val
def L26 (a : Fin 8) (c : Code) : Code := tab 301216282151742924358168858225423740304150898318069233455726707849831715453967731383429489439177605126532131399359584397440392447365496455484637812115899782032526243461656263615473384583298123052605222405600198560483760641462760921954097575177661617724120277702512979280006181400330636150247481576078225633930882638814723371754468671488 a.val c.val
def Q26 (a : Fin 8) (c : Code) : Code := tab 272028628445025471065753745990224860674610085350640918203926617438858975981626271263601393272567718408970142307417295433760521560031699827777661126664990319086309847944144114375947678046773125485737237371279566753347910099967148103834884232667344662037384582459454542163585416174791532864830575355982422189862641355538837798912 a.val c.val

theorem good26 : Good 2 26 8 pin26 T26 L26 Q26 where
  hn := by norm_num
  lin := by decide +kernel
  quad := by decide +kernel
  spl := by decide +kernel
  hL := by decide +kernel
  hQ := by decide +kernel
  hR := by decide +kernel
  hT := by decide +kernel
  alt := by decide +kernel
  anti := by decide +kernel
  jac := by decide +kernel
  short := by decide +kernel
  sq := by decide +kernel
  com := by decide +kernel
  qq := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel

theorem ok26_0 : Ok 2 26 L26 Q26 [1, 7] := by
  unfold Ok; decide +kernel

theorem ok26_1 : Ok 2 26 L26 Q26 [0, 6] := by
  unfold Ok; decide +kernel

theorem ok26_2 : Ok 2 26 L26 Q26 [3, 5, 3, 5] := by
  unfold Ok; decide +kernel

theorem ok26_3 : Ok 2 26 L26 Q26 [2, 4, 2, 4] := by
  unfold Ok; decide +kernel

theorem ok26_4 : Ok 2 26 L26 Q26 [6, 7, 6, 0, 1, 0] := by
  unfold Ok; decide +kernel

theorem der26 (i : Fin 26) : Der 2 26 pin26 T26 L26 Q26 [idx i] := by
  have h0 : Der 2 26 pin26 T26 L26 Q26 [7] := .init 4 (by decide)
  have h1 : Der 2 26 pin26 T26 L26 Q26 [8] := .init 5 (by decide)
  have h2 : Der 2 26 pin26 T26 L26 Q26 [20] := .init 6 (by decide)
  have h3 : Der 2 26 pin26 T26 L26 Q26 [21] := .init 7 (by decide)
  have h4 : Der 2 26 pin26 T26 L26 Q26 [7, 12] := .act _ ok26_1 _ _ h0 (by decide +kernel)
  have h5 : Der 2 26 pin26 T26 L26 Q26 [6, 7] := .act _ ok26_2 _ _ h0 (by decide +kernel)
  have h6 : Der 2 26 pin26 T26 L26 Q26 [8, 13] := .act _ ok26_0 _ _ h1 (by decide +kernel)
  have h7 : Der 2 26 pin26 T26 L26 Q26 [5, 8] := .act _ ok26_3 _ _ h1 (by decide +kernel)
  have h8 : Der 2 26 pin26 T26 L26 Q26 [25] := .brk _ _ _ h1 h0 (by decide +kernel)
  have h9 : Der 2 26 pin26 T26 L26 Q26 [20, 21, 25, 26] := .act _ ok26_0 _ _ h2 (by decide +kernel)
  have h10 : Der 2 26 pin26 T26 L26 Q26 [11, 19, 20] := .act _ ok26_3 _ _ h2 (by decide +kernel)
  have h11 : Der 2 26 pin26 T26 L26 Q26 [14, 21, 22] := .act _ ok26_2 _ _ h3 (by decide +kernel)
  have h12 : Der 2 26 pin26 T26 L26 Q26 [7, 12, 19] := .act _ ok26_3 _ _ h4 (by decide +kernel)
  have h13 : Der 2 26 pin26 T26 L26 Q26 [4, 6, 7, 14, 15] := .act _ ok26_0 _ _ h5 (by decide +kernel)
  have h14 : Der 2 26 pin26 T26 L26 Q26 [12, 15] := .act _ ok26_4 _ _ h5 (by decide +kernel)
  have h15 : Der 2 26 pin26 T26 L26 Q26 [14] := .brk _ _ _ h5 h3 (by decide +kernel)
  have h16 : Der 2 26 pin26 T26 L26 Q26 [3, 5, 8, 10, 11] := .act _ ok26_1 _ _ h7 (by decide +kernel)
  have h17 : Der 2 26 pin26 T26 L26 Q26 [10, 13] := .act _ ok26_4 _ _ h7 (by decide +kernel)
  have h18 : Der 2 26 pin26 T26 L26 Q26 [10, 11, 18, 19, 20] := .act _ ok26_1 _ _ h10 (by decide +kernel)
  have h19 : Der 2 26 pin26 T26 L26 Q26 [14, 15, 21, 22, 23] := .act _ ok26_0 _ _ h11 (by decide +kernel)
  have h20 : Der 2 26 pin26 T26 L26 Q26 [4, 7, 14, 15, 16, 24] := .act _ ok26_2 _ _ h13 (by decide +kernel)
  have h21 : Der 2 26 pin26 T26 L26 Q26 [24] := .brk _ _ _ h13 h5 (by decide +kernel)
  have h22 : Der 2 26 pin26 T26 L26 Q26 [2, 15, 16, 24] := .brk _ _ _ h13 h11 (by decide +kernel)
  have h23 : Der 2 26 pin26 T26 L26 Q26 [3, 8, 9, 10, 11, 17] := .act _ ok26_3 _ _ h16 (by decide +kernel)
  have h24 : Der 2 26 pin26 T26 L26 Q26 [17] := .brk _ _ _ h16 h7 (by decide +kernel)
  have h25 : Der 2 26 pin26 T26 L26 Q26 [1, 9, 10, 17] := .brk _ _ _ h16 h10 (by decide +kernel)
  have c0_0 : Der 2 26 pin26 T26 L26 Q26 [5, 13] := .add _ _ _ h6 h7 (by decide +kernel)
  have c0_1 : Der 2 26 pin26 T26 L26 Q26 [3, 8, 10, 11, 13] := .add _ _ _ c0_0 h16 (by decide +kernel)
  have c0_2 : Der 2 26 pin26 T26 L26 Q26 [3, 8, 11] := .add _ _ _ c0_1 h17 (by decide +kernel)
  have c0_3 : Der 2 26 pin26 T26 L26 Q26 [9, 10, 17] := .add _ _ _ c0_2 h23 (by decide +kernel)
  have c0_4 : Der 2 26 pin26 T26 L26 Q26 [1] := .add _ _ _ c0_3 h25 (by decide +kernel)
  have b0 : Der 2 26 pin26 T26 L26 Q26 [1] := c0_4
  have c1_0 : Der 2 26 pin26 T26 L26 Q26 [6, 12] := .add _ _ _ h4 h5 (by decide +kernel)
  have c1_1 : Der 2 26 pin26 T26 L26 Q26 [4, 7, 12, 14, 15] := .add _ _ _ c1_0 h13 (by decide +kernel)
  have c1_2 : Der 2 26 pin26 T26 L26 Q26 [4, 7, 14] := .add _ _ _ c1_1 h14 (by decide +kernel)
  have c1_3 : Der 2 26 pin26 T26 L26 Q26 [15, 16, 24] := .add _ _ _ c1_2 h20 (by decide +kernel)
  have c1_4 : Der 2 26 pin26 T26 L26 Q26 [2] := .add _ _ _ c1_3 h22 (by decide +kernel)
  have b1 : Der 2 26 pin26 T26 L26 Q26 [2] := c1_4
  have c2_0 : Der 2 26 pin26 T26 L26 Q26 [8, 20] := .add _ _ _ h1 h2 (by decide +kernel)
  have c2_1 : Der 2 26 pin26 T26 L26 Q26 [7, 8, 12, 20] := .add _ _ _ c2_0 h4 (by decide +kernel)
  have c2_2 : Der 2 26 pin26 T26 L26 Q26 [7, 12, 13, 20] := .add _ _ _ c2_1 h6 (by decide +kernel)
  have c2_3 : Der 2 26 pin26 T26 L26 Q26 [5, 7, 8, 12, 13, 20] := .add _ _ _ c2_2 h7 (by decide +kernel)
  have c2_4 : Der 2 26 pin26 T26 L26 Q26 [5, 7, 8, 11, 12, 13, 19] := .add _ _ _ c2_3 h10 (by decide +kernel)
  have c2_5 : Der 2 26 pin26 T26 L26 Q26 [5, 8, 11, 13] := .add _ _ _ c2_4 h12 (by decide +kernel)
  have c2_6 : Der 2 26 pin26 T26 L26 Q26 [3, 10, 13] := .add _ _ _ c2_5 h16 (by decide +kernel)
  have c2_7 : Der 2 26 pin26 T26 L26 Q26 [3] := .add _ _ _ c2_6 h17 (by decide +kernel)
  have b2 : Der 2 26 pin26 T26 L26 Q26 [3] := c2_7
  have c3_0 : Der 2 26 pin26 T26 L26 Q26 [12] := .add _ _ _ h0 h4 (by decide +kernel)
  have c3_1 : Der 2 26 pin26 T26 L26 Q26 [6, 7, 12] := .add _ _ _ c3_0 h5 (by decide +kernel)
  have c3_2 : Der 2 26 pin26 T26 L26 Q26 [4, 12, 14, 15] := .add _ _ _ c3_1 h13 (by decide +kernel)
  have c3_3 : Der 2 26 pin26 T26 L26 Q26 [4, 14] := .add _ _ _ c3_2 h14 (by decide +kernel)
  have c3_4 : Der 2 26 pin26 T26 L26 Q26 [4] := .add _ _ _ c3_3 h15 (by decide +kernel)
  have b3 : Der 2 26 pin26 T26 L26 Q26 [4] := c3_4
  have c4_0 : Der 2 26 pin26 T26 L26 Q26 [5] := .add _ _ _ h1 h7 (by decide +kernel)
  have b4 : Der 2 26 pin26 T26 L26 Q26 [5] := c4_0
  have c5_0 : Der 2 26 pin26 T26 L26 Q26 [6] := .add _ _ _ h0 h5 (by decide +kernel)
  have b5 : Der 2 26 pin26 T26 L26 Q26 [6] := c5_0
  have b6 : Der 2 26 pin26 T26 L26 Q26 [7] := h0
  have b7 : Der 2 26 pin26 T26 L26 Q26 [8] := h1
  have c8_0 : Der 2 26 pin26 T26 L26 Q26 [5] := .add _ _ _ h1 h7 (by decide +kernel)
  have c8_1 : Der 2 26 pin26 T26 L26 Q26 [3, 8, 10, 11] := .add _ _ _ c8_0 h16 (by decide +kernel)
  have c8_2 : Der 2 26 pin26 T26 L26 Q26 [9, 17] := .add _ _ _ c8_1 h23 (by decide +kernel)
  have c8_3 : Der 2 26 pin26 T26 L26 Q26 [9] := .add _ _ _ c8_2 h24 (by decide +kernel)
  have b8 : Der 2 26 pin26 T26 L26 Q26 [9] := c8_3
  have c9_0 : Der 2 26 pin26 T26 L26 Q26 [13] := .add _ _ _ h1 h6 (by decide +kernel)
  have c9_1 : Der 2 26 pin26 T26 L26 Q26 [10] := .add _ _ _ c9_0 h17 (by decide +kernel)
  have b9 : Der 2 26 pin26 T26 L26 Q26 [10] := c9_1
  have c10_0 : Der 2 26 pin26 T26 L26 Q26 [7, 12, 20] := .add _ _ _ h2 h4 (by decide +kernel)
  have c10_1 : Der 2 26 pin26 T26 L26 Q26 [7, 11, 12, 19] := .add _ _ _ c10_0 h10 (by decide +kernel)
  have c10_2 : Der 2 26 pin26 T26 L26 Q26 [11] := .add _ _ _ c10_1 h12 (by decide +kernel)
  have b10 : Der 2 26 pin26 T26 L26 Q26 [11] := c10_2
  have c11_0 : Der 2 26 pin26 T26 L26 Q26 [12] := .add _ _ _ h0 h4 (by decide +kernel)
  have b11 : Der 2 26 pin26 T26 L26 Q26 [12] := c11_0
  have c12_0 : Der 2 26 pin26 T26 L26 Q26 [13] := .add _ _ _ h1 h6 (by decide +kernel)
  have b12 : Der 2 26 pin26 T26 L26 Q26 [13] := c12_0
  have b13 : Der 2 26 pin26 T26 L26 Q26 [14] := h15
  have c14_0 : Der 2 26 pin26 T26 L26 Q26 [12] := .add _ _ _ h0 h4 (by decide +kernel)
  have c14_1 : Der 2 26 pin26 T26 L26 Q26 [15] := .add _ _ _ c14_0 h14 (by decide +kernel)
  have b14 : Der 2 26 pin26 T26 L26 Q26 [15] := c14_1
  have c15_0 : Der 2 26 pin26 T26 L26 Q26 [6] := .add _ _ _ h0 h5 (by decide +kernel)
  have c15_1 : Der 2 26 pin26 T26 L26 Q26 [4, 7, 14, 15] := .add _ _ _ c15_0 h13 (by decide +kernel)
  have c15_2 : Der 2 26 pin26 T26 L26 Q26 [16, 24] := .add _ _ _ c15_1 h20 (by decide +kernel)
  have c15_3 : Der 2 26 pin26 T26 L26 Q26 [16] := .add _ _ _ c15_2 h21 (by decide +kernel)
  have b15 : Der 2 26 pin26 T26 L26 Q26 [16] := c15_3
  have b16 : Der 2 26 pin26 T26 L26 Q26 [17] := h24
  have c17_0 : Der 2 26 pin26 T26 L26 Q26 [13] := .add _ _ _ h1 h6 (by decide +kernel)
  have c17_1 : Der 2 26 pin26 T26 L26 Q26 [11, 13, 19, 20] := .add _ _ _ c17_0 h10 (by decide +kernel)
  have c17_2 : Der 2 26 pin26 T26 L26 Q26 [10, 11, 19, 20] := .add _ _ _ c17_1 h17 (by decide +kernel)
  have c17_3 : Der 2 26 pin26 T26 L26 Q26 [18] := .add _ _ _ c17_2 h18 (by decide +kernel)
  have b17 : Der 2 26 pin26 T26 L26 Q26 [18] := c17_3
  have c18_0 : Der 2 26 pin26 T26 L26 Q26 [19] := .add _ _ _ h4 h12 (by decide +kernel)
  have b18 : Der 2 26 pin26 T26 L26 Q26 [19] := c18_0
  have b19 : Der 2 26 pin26 T26 L26 Q26 [20] := h2
  have b20 : Der 2 26 pin26 T26 L26 Q26 [21] := h3
  have c21_0 : Der 2 26 pin26 T26 L26 Q26 [14, 22] := .add _ _ _ h3 h11 (by decide +kernel)
  have c21_1 : Der 2 26 pin26 T26 L26 Q26 [22] := .add _ _ _ c21_0 h15 (by decide +kernel)
  have b21 : Der 2 26 pin26 T26 L26 Q26 [22] := c21_1
  have c22_0 : Der 2 26 pin26 T26 L26 Q26 [12] := .add _ _ _ h0 h4 (by decide +kernel)
  have c22_1 : Der 2 26 pin26 T26 L26 Q26 [12, 14, 21, 22] := .add _ _ _ c22_0 h11 (by decide +kernel)
  have c22_2 : Der 2 26 pin26 T26 L26 Q26 [14, 15, 21, 22] := .add _ _ _ c22_1 h14 (by decide +kernel)
  have c22_3 : Der 2 26 pin26 T26 L26 Q26 [23] := .add _ _ _ c22_2 h19 (by decide +kernel)
  have b22 : Der 2 26 pin26 T26 L26 Q26 [23] := c22_3
  have b23 : Der 2 26 pin26 T26 L26 Q26 [24] := h21
  have b24 : Der 2 26 pin26 T26 L26 Q26 [25] := h8
  have c25_0 : Der 2 26 pin26 T26 L26 Q26 [20, 21] := .add _ _ _ h2 h3 (by decide +kernel)
  have c25_1 : Der 2 26 pin26 T26 L26 Q26 [20, 21, 25] := .add _ _ _ c25_0 h8 (by decide +kernel)
  have c25_2 : Der 2 26 pin26 T26 L26 Q26 [26] := .add _ _ _ c25_1 h9 (by decide +kernel)
  have b25 : Der 2 26 pin26 T26 L26 Q26 [26] := c25_2
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25

theorem ne5 : ∃ i j l : Fin 5, wN 5 (T5 (idx i) (idx j)) l.val = 1 := ⟨0, 1, 4, by decide +kernel⟩
theorem ne7 : ∃ i j l : Fin 7, wN 7 (T7 (idx i) (idx j)) l.val = 1 := ⟨0, 1, 5, by decide +kernel⟩
theorem ne26 : ∃ i j l : Fin 26, wN 26 (T26 (idx i) (idx j)) l.val = 1 := ⟨0, 1, 24, by decide +kernel⟩

end OMA.P_mo_435262_c2

open OMA.P_mo_435262_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_435262_c2.main := by
  intro k K _ _
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_⟩
  · intro _ _
    exact ⟨assoc_of good5 k der5 ne5, assoc_of good26 k der26 ne26⟩
  · intro _ _
    exact assoc_of good7 k der7 ne7
