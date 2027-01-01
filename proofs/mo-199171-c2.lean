import OMAStatements.S_mo_199171_c2

open OMA.S_mo_199171_c2
open Finset
open scoped BigOperators symmDiff

namespace OMA

private def supp {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

private theorem binaryVal (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem supp_inj {n : ℕ} : Function.Injective (@supp n) := by
  intro x y h
  funext i
  have hi : x i ≠ 0 ↔ y i ≠ 0 := by
    have ht : i ∈ supp x ↔ i ∈ supp y := by rw [h]
    simpa only [supp, mem_filter, mem_univ, true_and] using ht
  rcases binaryVal (x i) with hx | hx <;>
    rcases binaryVal (y i) with hy | hy <;> simp_all

private theorem supp_card {n : ℕ} (x : Cube n) :
    (supp x).card = hammingDist x 0 := by rfl

private theorem dist_eq {n : ℕ} (x y : Cube n) :
    hammingDist x y = (supp x ∆ supp y).card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_symmDiff, supp, mem_filter, mem_univ, true_and]
  rcases binaryVal (x i) with hx | hx <;>
    rcases binaryVal (y i) with hy | hy <;> simp [hx, hy]

private def vec {n : ℕ} (s : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ s then 1 else 0

private theorem supp_vec {n : ℕ} (s : Finset (Fin n)) : supp (vec s) = s := by
  ext i
  simp [supp, vec]

private theorem sphere_card (n r : ℕ) : (hamSphere n r).card = n.choose r := by
  rw [← show (powersetCard r (univ : Finset (Fin n))).card = n.choose r by simp]
  apply Finset.card_bij (fun x _ => supp x)
  · intro x hx
    simpa only [mem_powersetCard, subset_univ, true_and, supp_card] using
      (mem_filter.mp hx).2
  · intro x _ y _ h
    exact supp_inj h
  · intro s hs
    refine ⟨vec s, ?_, supp_vec s⟩
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [← supp_card, supp_vec]
      exact (mem_powersetCard.mp hs).2⟩

private def small (n k : ℕ) : Finset (Finset (Fin n)) :=
  (range (k+1)).biUnion fun j => powersetCard j univ

private theorem mem_small {n k : ℕ} {s : Finset (Fin n)} :
    s ∈ small n k ↔ s.card ≤ k := by
  simp only [small, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨s.card, by omega, rfl⟩

private theorem small_card {n k : ℕ} (hn : 1 ≤ n) :
    (small n k).card ≤ (k+1)*n^k := by
  calc
    _ ≤ ∑ j ∈ range (k+1), (powersetCard j (univ : Finset (Fin n))).card :=
      card_biUnion_le
    _ ≤ ∑ _j ∈ range (k+1), n^k := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp

private theorem ball_upper {n k : ℕ} (hn : 1 ≤ n) :
    ballSize n k ≤ (k+1)*n^k := by
  unfold ballSize
  refine (card_le_card_of_injOn supp ?_ supp_inj.injOn).trans (small_card hn)
  intro x hx
  exact mem_small.mpr ((supp_card x).trans_le (mem_filter.mp hx).2)

private theorem ball_lower (n k : ℕ) : n.choose k ≤ ballSize n k := by
  rw [← sphere_card]
  exact card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.le⟩)

private theorem cap {n r k : ℕ} (hn : 1 ≤ n) (x : Cube n)
    (hx : x ∈ hamSphere n r) :
    ((hamBall (2*k) x).filter fun y => y ∈ hamSphere n r).card ≤
      2^r * ((k+1)*n^k) := by
  let s := supp x
  have hs : s.card = r := (supp_card x).trans (mem_filter.mp hx).2
  rw [← show s.powerset.card = 2^r by rw [card_powerset, hs]]
  refine (card_le_card_of_injOn (fun y => (supp y ∩ s, supp y \ s))
    (t := s.powerset ×ˢ small n k) ?_ ?_).trans ?_
  · intro y hy
    have hyb : y ∈ hamBall (2*k) x := (mem_filter.mp hy).1
    have hys : y ∈ hamSphere n r := (mem_filter.mp hy).2
    change (supp y ∩ s, supp y \ s) ∈ s.powerset ×ˢ small n k
    rw [mem_product, mem_powerset, mem_small]
    refine ⟨inter_subset_right, ?_⟩
    have hyc : (supp y).card = s.card := (supp_card y).trans (((mem_filter.mp hys).2.trans hs.symm))
    have hd := (mem_filter.mp hyb).2
    rw [dist_eq] at hd
    change (supp y ∆ s).card ≤ 2*k at hd
    have hdj : Disjoint (supp y \ s) (s \ supp y) := by
      rw [disjoint_left]
      intro i hi hj
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    rw [Finset.symmDiff_def, card_union_of_disjoint hdj] at hd
    have h₁ := card_sdiff_add_card_inter (supp y) s
    have h₂ := card_sdiff_add_card_inter s (supp y)
    rw [inter_comm s] at h₂
    change (supp y \ s).card ≤ k
    omega
  · intro y _ z _ h
    apply supp_inj
    have h₁ : supp y ∩ s = supp z ∩ s := congrArg Prod.fst h
    have h₂ : supp y \ s = supp z \ s := congrArg Prod.snd h
    ext i
    by_cases hi : i ∈ s
    · have ht : i ∈ supp y ∩ s ↔ i ∈ supp z ∩ s := by rw [h₁]
      simpa only [mem_inter, hi, and_true] using ht
    · have ht : i ∈ supp y \ s ↔ i ∈ supp z \ s := by rw [h₂]
      simpa only [mem_sdiff, hi, not_false_eq_true, and_true] using ht
  · rw [card_product]
    exact Nat.mul_le_mul_left _ (small_card hn)

private theorem choose_lower (m r k : ℕ) (hk : k ≤ r) :
    m^k ≤ (m+r).choose k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ, ← Nat.mul_assoc, Nat.choose_succ_right_eq]
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199171_c2.main) := by
  rintro ⟨C, c, h⟩
  let k := c+1
  let p := 2*k
  let r := p+1
  let D := C * (r+1) * (2^r*(k+1)) * r.factorial * p.factorial * (r+1)^(c+r+k)
  let m := D+1
  let n := m+r
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnr : n ≤ (r+1)*m := by
    dsimp [n]
    rw [Nat.add_mul, one_mul, Nat.add_comm m]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  obtain ⟨L, X, hX, hc, ho⟩ := h n r p (by dsimp [r]; omega) (by dsimp [n]; omega)
  have cov : (hamSphere n r).card ≤ X.card * (2^r*(k+1)*n^k) := by
    have hsub : hamSphere n r ⊆ X.biUnion (fun x =>
        (hamBall p x).filter fun y => y ∈ hamSphere n r) := by
      intro y hy
      obtain ⟨x,hx,hyx⟩ := mem_biUnion.mp (hc hy)
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hyx,hy⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _x ∈ X, 2^r*(k+1)*n^k := by
        apply sum_le_sum
        intro x hx
        simpa only [mul_assoc] using cap hn x ((hX x).mp hx).1
      _ = _ := by simp
  have hr : m^r ≤ X.card * (2^r*(k+1)*n^k) * r.factorial :=
    (choose_lower m r r le_rfl).trans (by rw [← sphere_card]; exact Nat.mul_le_mul_right _ cov)
  have hp : m^p ≤ ballSize n p * p.factorial :=
    (choose_lower m r p (by dsimp [r]; omega)).trans (Nat.mul_le_mul_right _ (ball_lower n p))
  have bound : m^(r+p) ≤ D*m^(c+r+k) := calc
    _ = m^r*m^p := pow_add ..
    _ ≤ _ := Nat.mul_le_mul hr hp
    _ = (X.card * ballSize n p) * ((2^r*(k+1))*r.factorial*p.factorial*n^k) := by ac_rfl
    _ ≤ (C*n^c*((r+1)*n^r)) * ((2^r*(k+1))*r.factorial*p.factorial*n^k) :=
      Nat.mul_le_mul_right _ (ho.trans (Nat.mul_le_mul_left _ (ball_upper hn)))
    _ = (C*(r+1)*(2^r*(k+1))*r.factorial*p.factorial)*n^(c+r+k) := by
      simp only [pow_add]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnr _)
    _ = _ := by unfold D; rw [mul_pow]; ring
  have he : r+p = c+r+k+1 := by dsimp [p, k]; omega
  rw [he, pow_succ] at bound
  rw [Nat.mul_comm D] at bound
  have hh := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by omega : 0 < m))
  dsimp [m] at hh
  omega

