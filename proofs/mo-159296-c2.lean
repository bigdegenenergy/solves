import OMAStatements.S_mo_159296_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_159296_c2
open Polynomial Filter Topology

namespace OMA.P_mo_159296_c2

open Classical

private lemma coprime_consecutive (k : ℕ) : Nat.Coprime k (k + 1) := by
  simp [Nat.coprime_self_add_right]

private lemma squarefree_mul_consecutive_iff (k : ℕ) :
    Squarefree (k * (k + 1)) ↔ Squarefree k ∧ Squarefree (k + 1) := by
  rw [Nat.squarefree_mul (coprime_consecutive k)]

private lemma not_isSquare_int_of_squarefree_ge_two {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) :
    ¬ IsSquare (n : ℤ) := by
  rintro ⟨r, hr⟩
  have hnat : n = r.natAbs * r.natAbs := by
    have h1 : (n : ℤ) = (r.natAbs : ℤ) * (r.natAbs : ℤ) := by
      have : (r.natAbs : ℤ) ^ 2 = r ^ 2 := Int.natAbs_sq r
      nlinarith
    exact_mod_cast h1
  have hu : IsUnit r.natAbs := hsq r.natAbs (by rw [hnat])
  have hm : r.natAbs = 1 := Nat.isUnit_iff.mp hu
  rw [hm] at hnat
  omega

private lemma exists_consecutive_eq_sq_mul {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) :
    ∃ k b : ℕ, 0 < k ∧ 0 < b ∧ (k : ℤ) * ((k : ℤ) + 1) = (n : ℤ) * (b : ℤ) ^ 2 := by
  have hnsq : ¬ IsSquare (n : ℤ) := not_isSquare_int_of_squarefree_ge_two hn hsq
  have hd : (0 : ℤ) < (n : ℤ) := by omega
  obtain ⟨u, v, huv, hv⟩ := Pell.exists_of_not_isSquare hd hnsq
  have hu : u ≠ 0 := by
    intro h0
    subst h0
    nlinarith
  set u' : ℤ := u ^ 2 + (n : ℤ) * v ^ 2
  set b : ℕ := (u * v).natAbs
  have hb_pos : 0 < b := Int.natAbs_pos.mpr (mul_ne_zero hu hv)
  have hbq : (b : ℤ) ^ 2 = u ^ 2 * v ^ 2 := by
    dsimp [b]
    rw [Int.natAbs_sq]
    ring
  have hu'_sq : u' ^ 2 = 1 + 4 * (n : ℤ) * (b : ℤ) ^ 2 := by
    dsimp [u']
    rw [hbq]
    nlinarith
  have hu'_ge : 3 ≤ u' := by
    have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
    have hn2 : (2 : ℤ) ≤ (n : ℤ) := by omega
    have hu'_nn : 0 ≤ u' := by positivity
    nlinarith
  have hu'_odd : u' % 2 = 1 := by
    have hmod : u' ^ 2 % 4 = 1 := by
      rw [hu'_sq]
      have : 1 + 4 * (n : ℤ) * (b : ℤ) ^ 2 = 1 + 4 * ((n : ℤ) * (b : ℤ) ^ 2) := by ring
      rw [this]
      omega
    have hne : u' % 2 ≠ 0 := by
      intro he
      have hd : (2 : ℤ) ∣ u' := Int.dvd_of_emod_eq_zero he
      obtain ⟨w, hw⟩ := hd
      have : u' ^ 2 = 4 * w ^ 2 := by rw [hw]; ring
      omega
    omega
  set k : ℕ := ((u' - 1) / 2).toNat
  have hk_eq : 2 * (k : ℤ) + 1 = u' := by
    dsimp [k]
    omega
  have hk_pos : 0 < k := by
    dsimp [k]
    omega
  refine ⟨k, b, hk_pos, hb_pos, ?_⟩
  have hmain : (2 * (k : ℤ) + 1) ^ 2 = 1 + 4 * (n : ℤ) * (b : ℤ) ^ 2 := by
    rw [hk_eq, hu'_sq]
  nlinarith

private lemma not_exists_consecutive_eq_sq :
    ¬ ∃ k b : ℕ, 0 < k ∧ 0 < b ∧ (k : ℤ) * ((k : ℤ) + 1) = (1 : ℤ) * (b : ℤ) ^ 2 := by
  rintro ⟨k, b, hk, hb, h⟩
  have h1 : (k : ℤ) ^ 2 < (b : ℤ) ^ 2 := by nlinarith
  have h2 : (b : ℤ) ^ 2 < ((k : ℤ) + 1) ^ 2 := by nlinarith
  have h3 : (k : ℤ) < (b : ℤ) := by nlinarith
  have h4 : (b : ℤ) < (k : ℤ) + 1 := by nlinarith
  omega

private lemma part1 (g : ℤ[X]) (x : ℕ) : N₂ g x ≤ N₃ g x ∧ N₃ g x ≤ N₂ X x := by
  constructor
  · unfold N₂ N₃ countUpTo
    refine Finset.card_le_card ?_
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.1, ?_⟩
    obtain ⟨k, hk, hgk⟩ := hi.2.2
    exact ⟨k, 1, hk, by norm_num, by simpa using hgk⟩
  · unfold N₃ N₂ countUpTo
    refine Finset.card_le_card ?_
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.1, i + 1, Nat.succ_pos i, ?_⟩
    simp

private lemma part2 (x : ℕ) : N₃ X x = N₂ X x :=
  le_antisymm (part1 X x).2 (part1 X x).1

private lemma part3 (x : ℕ) (hx : 0 < x) : N₃ (X * (X + 1)) x + 1 = N₂ X x := by
  set f : ℤ[X] := X * (X + 1)
  set s3 := (Finset.range x).filter fun i =>
    Squarefree (i + 1) ∧ ∃ k b : ℕ, 0 < k ∧ 0 < b ∧ f.eval (k : ℤ) = ((i + 1 : ℕ) : ℤ) * (b : ℤ) ^ 2
  set s2 := (Finset.range x).filter fun i =>
    Squarefree (i + 1) ∧ ∃ k : ℕ, 0 < k ∧ X.eval (k : ℤ) = ((i + 1 : ℕ) : ℤ)
  have hnot : (0 : ℕ) ∉ s3 := by
    simp only [s3, Finset.mem_filter, not_and]
    intro _ _ h
    apply not_exists_consecutive_eq_sq
    obtain ⟨k, b, hk, hb, heq⟩ := h
    refine ⟨k, b, hk, hb, ?_⟩
    simpa [f] using heq
  have hs2 : s2 = insert 0 s3 := by
    ext i
    simp only [s2, s3, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [true_or, iff_true]
      exact ⟨hx, squarefree_one, 1, by norm_num, by simp⟩
    · simp only [hi0, false_or]
      constructor
      · rintro ⟨hix, hsq, _⟩
        have hge2 : 2 ≤ i + 1 := by omega
        obtain ⟨k, b, hk, hb, heq⟩ := exists_consecutive_eq_sq_mul hge2 hsq
        refine ⟨hix, hsq, k, b, hk, hb, ?_⟩
        simpa [f] using heq
      · rintro ⟨hix, hsq, _⟩
        exact ⟨hix, hsq, i + 1, Nat.succ_pos i, by simp⟩
  have hcard : s2.card = s3.card + 1 := by
    rw [hs2, Finset.card_insert_of_notMem hnot]
  unfold N₃ N₂ countUpTo
  convert hcard.symm

private noncomputable def triRoot (x : ℕ) : ℕ :=
  Nat.find (show ∃ m : ℕ, x < (m + 1) * (m + 2) from ⟨x, by nlinarith⟩)

private lemma triRoot_spec (x : ℕ) :
    triRoot x * (triRoot x + 1) ≤ x ∧ x < (triRoot x + 1) * (triRoot x + 2) := by
  have hlt : x < (triRoot x + 1) * (triRoot x + 2) :=
    Nat.find_spec (show ∃ m : ℕ, x < (m + 1) * (m + 2) from ⟨x, by nlinarith⟩)
  refine ⟨?_, hlt⟩
  by_cases h0 : triRoot x = 0
  · simp [h0]
  · have hmin := Nat.find_min
      (show ∃ m : ℕ, x < (m + 1) * (m + 2) from ⟨x, by nlinarith⟩)
      (m := triRoot x - 1) (by change triRoot x - 1 < triRoot x; omega)
    have h1 : triRoot x - 1 + 1 = triRoot x := by omega
    have h2 : triRoot x - 1 + 2 = triRoot x + 1 := by omega
    rw [h1, h2] at hmin
    omega

private lemma mul_succ_le_iff_le_triRoot (k x : ℕ) :
    k * (k + 1) ≤ x ↔ k ≤ triRoot x := by
  obtain ⟨hlo, hhi⟩ := triRoot_spec x
  constructor
  · intro hk
    by_contra h
    have hlt : triRoot x < k := Nat.lt_of_not_ge h
    have : (triRoot x + 1) * (triRoot x + 2) ≤ k * (k + 1) := by nlinarith
    omega
  · intro hk
    have : k * (k + 1) ≤ triRoot x * (triRoot x + 1) := by nlinarith
    omega

private lemma n2_f_eq_n1_f (x : ℕ) :
    N₂ (X * (X + 1)) x = N₁ (X * (X + 1)) (triRoot x) := by
  set f : ℤ[X] := X * (X + 1)
  set s1 := (Finset.range (triRoot x)).filter fun i =>
    Squarefree (f.eval ((i + 1 : ℕ) : ℤ)).toNat
  set s2 := (Finset.range x).filter fun j =>
    Squarefree (j + 1) ∧ ∃ k : ℕ, 0 < k ∧ f.eval (k : ℤ) = ((j + 1 : ℕ) : ℤ)
  have hbij : s1.card = s2.card := by
    refine Finset.card_bij (fun i _ => (i + 1) * (i + 2) - 1) ?_ ?_ ?_
    · intro i hi
      simp only [s1, Finset.mem_filter, Finset.mem_range] at hi
      simp only [s2, Finset.mem_filter, Finset.mem_range]
      have heval : (f.eval ((i + 1 : ℕ) : ℤ)).toNat = (i + 1) * (i + 2) := by
        have h1 : f.eval ((i + 1 : ℕ) : ℤ) = (((i + 1) * (i + 2) : ℕ) : ℤ) := by
          simp only [f, eval_mul, eval_add, eval_X, eval_one]
          push_cast
          ring
        rw [h1, Int.toNat_natCast]
      have hpos : 1 ≤ (i + 1) * (i + 2) := by nlinarith
      have hle : (i + 1) * (i + 2) ≤ x := (mul_succ_le_iff_le_triRoot (i + 1) x).mpr (by omega)
      refine ⟨by omega, ?_, i + 1, Nat.succ_pos i, ?_⟩
      · have : (i + 1) * (i + 2) - 1 + 1 = (i + 1) * (i + 2) := by omega
        rw [this, ← heval]
        exact hi.2
      · have : (i + 1) * (i + 2) - 1 + 1 = (i + 1) * (i + 2) := by omega
        rw [this]
        simp only [f, eval_mul, eval_add, eval_X, eval_one]
        push_cast
        ring
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : 1 ≤ (i₁ + 1) * (i₁ + 2) := by nlinarith
      have h2 : 1 ≤ (i₂ + 1) * (i₂ + 2) := by nlinarith
      have hmul : (i₁ + 1) * (i₁ + 2) = (i₂ + 1) * (i₂ + 2) := by omega
      nlinarith
    · intro j hj
      simp only [s2, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjx, hsq, k, hk, heq⟩ := hj
      have hkmul : k * (k + 1) = j + 1 := by
        have : ((k * (k + 1) : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) := by
          simpa [f, mul_comm, mul_left_comm, mul_assoc] using heq
        exact_mod_cast this
      have hk_le : k ≤ triRoot x := (mul_succ_le_iff_le_triRoot k x).mp (by omega)
      refine ⟨k - 1, ?_, ?_⟩
      · simp only [s1, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
        have : (f.eval (k : ℤ)).toNat = j + 1 := by
          rw [heq]
          simp
        rw [this]
        exact hsq
      · have hsub1 : k - 1 + 1 = k := by omega
        have hsub2 : k - 1 + 2 = k + 1 := by omega
        rw [hsub1, hsub2, hkmul]
        omega
  unfold N₂ N₁ countUpTo
  convert hbij.symm

private lemma triRoot_tendsto_atTop : Tendsto triRoot atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M * (M + 1), fun x hx => ?_⟩
  exact (mul_succ_le_iff_le_triRoot M x).mp hx

private lemma tendsto_triRoot_div_sqrt :
    Tendsto (fun x : ℕ => (triRoot x : ℝ) / Real.sqrt (x : ℝ)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun x : ℕ => (1 : ℝ) - 2 / Real.sqrt (x : ℝ)) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun x : ℕ => Real.sqrt (x : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun x : ℕ => (2 : ℝ) / Real.sqrt (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hhi : x < (triRoot x + 1) * (triRoot x + 2) := (triRoot_spec x).2
    have hsq_le : (x : ℝ) ≤ ((triRoot x : ℝ) + 2) ^ 2 := by
      have : x ≤ (triRoot x + 2) ^ 2 := by nlinarith
      exact_mod_cast this
    have hrt_le : Real.sqrt (x : ℝ) ≤ (triRoot x : ℝ) + 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
    have hs_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < x by omega))
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hs_pos]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hlo : triRoot x * (triRoot x + 1) ≤ x := (triRoot_spec x).1
    have hsq_le : (triRoot x : ℝ) ^ 2 ≤ (x : ℝ) := by
      have : (triRoot x) ^ 2 ≤ x := by nlinarith
      exact_mod_cast this
    have hm_le : (triRoot x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ triRoot x)]
      exact Real.sqrt_le_sqrt hsq_le
    have hs_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < x by omega))
    exact (div_le_one hs_pos).mpr hm_le

private def primesLe (P : ℕ) : Finset ℕ := (Finset.range (P + 1)).filter Nat.Prime

private def sieveCond (r p n : ℕ) : Prop :=
  if r = 1 then ¬ (p ^ 2 ∣ n) else ¬ (p ^ 2 ∣ n) ∧ ¬ (p ^ 2 ∣ n + 1)

private lemma sieveCond_mod (r p x : ℕ) :
    sieveCond r p (x % (p ^ 2)) ↔ sieveCond r p x := by
  have h1 : p ^ 2 ∣ x % (p ^ 2) ↔ p ^ 2 ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  have h2 : p ^ 2 ∣ x % (p ^ 2) + 1 ↔ p ^ 2 ∣ x + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  unfold sieveCond
  simp [h1, h2]

private lemma sieveCond_dvd_mod {r p M x : ℕ} (hdvd : p ^ 2 ∣ M) :
    sieveCond r p (x % M) ↔ sieveCond r p x := by
  have hmod : (x % M) % (p ^ 2) = x % (p ^ 2) := Nat.mod_mod_of_dvd x hdvd
  rw [← sieveCond_mod r p (x % M), hmod, sieveCond_mod]

private lemma card_filter_range_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (P Q : ℕ → Prop)
    (hP : ∀ x, P (x % a) ↔ P x) (hQ : ∀ x, Q (x % b) ↔ Q x) :
    ((Finset.range (a * b)).filter fun x => P x ∧ Q x).card =
    ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card := by
  have hprod_card :
      (((Finset.range a).filter P) ×ˢ ((Finset.range b).filter Q)).card =
      ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card :=
    Finset.card_product _ _
  rw [← hprod_card]
  have hinj_full : Set.InjOn (fun x : ℕ => (x % a, x % b)) (Finset.range (a * b) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    have hma : x % a = y % a := congrArg Prod.fst hxy
    have hmb : x % b = y % b := congrArg Prod.snd hxy
    have hle_eq : ∀ u v : ℕ, u ≤ v → v < a * b → u % a = v % a → u % b = v % b → u = v := by
      intro u v huv hv hua hub
      have da : a ∣ v - u := (Nat.modEq_iff_dvd' huv).mp hua
      have db : b ∣ v - u := (Nat.modEq_iff_dvd' huv).mp hub
      have dab : a * b ∣ v - u := hab.mul_dvd_of_dvd_of_dvd da db
      have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt dab (by omega)
      omega
    rcases le_total x y with h | h
    · exact hle_eq x y h hy hma hmb
    · exact (hle_eq y x h hx hma.symm hmb.symm).symm
  have himg_full : (Finset.range (a * b)).image (fun x => (x % a, x % b)) =
      Finset.range a ×ˢ Finset.range b := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_product] at hp ⊢
      obtain ⟨x, _, rfl⟩ := hp
      exact ⟨Nat.mod_lt x ha, Nat.mod_lt x hb⟩
    · rw [Finset.card_image_of_injOn hinj_full, Finset.card_product,
        Finset.card_range, Finset.card_range, Finset.card_range]
  refine Finset.card_bij (fun x _ => (x % a, x % b)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt x ha, (hP x).mpr hx.2.1⟩, ⟨Nat.mod_lt x hb, (hQ x).mpr hx.2.2⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hxy
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact hinj_full hx₁.1 hx₂.1 hxy
  · intro uv huv
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at huv
    have huv_mem : uv ∈ (Finset.range (a * b)).image (fun x => (x % a, x % b)) := by
      rw [himg_full]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr huv.1.1, Finset.mem_range.mpr huv.2.1⟩
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp huv_mem
    refine ⟨x, ?_, hfx⟩
    simp only [Finset.mem_filter]
    have hma : x % a = uv.1 := congrArg Prod.fst hfx
    have hmb : x % b = uv.2 := congrArg Prod.snd hfx
    exact ⟨hx, (hP x).mp (hma ▸ huv.1.2), (hQ x).mp (hmb ▸ huv.2.2)⟩

private lemma card_filter_single_prime {r p : ℕ} (hr : r = 1 ∨ r = 2) (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter (sieveCond r p)).card = p ^ 2 - r := by
  have hp2 : 4 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  rcases hr with rfl | rfl
  · have hset : (Finset.range (p ^ 2)).filter (sieveCond 1 p) = (Finset.range (p ^ 2)).erase 0 := by
      ext x
      simp only [sieveCond, ↓reduceIte, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hnd⟩
        refine ⟨?_, hx⟩
        intro h0
        subst h0
        exact hnd (dvd_zero _)
      · rintro ⟨hne, hx⟩
        refine ⟨hx, ?_⟩
        intro hd
        have := Nat.eq_zero_of_dvd_of_lt hd hx
        exact hne this
    rw [hset, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  · have hset : (Finset.range (p ^ 2)).filter (sieveCond 2 p) =
        ((Finset.range (p ^ 2)).erase 0).erase (p ^ 2 - 1) := by
      ext x
      simp only [sieveCond, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.mem_filter,
        Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hnd1, hnd2⟩
        refine ⟨?_, ?_, hx⟩
        · intro h
          subst h
          exact hnd2 (by rw [show p ^ 2 - 1 + 1 = p ^ 2 by omega])
        · intro h0
          subst h0
          exact hnd1 (dvd_zero _)
      · rintro ⟨hne2, hne1, hx⟩
        refine ⟨hx, ?_, ?_⟩
        · intro hd
          exact hne1 (Nat.eq_zero_of_dvd_of_lt hd hx)
        · intro hd
          have hpos : 0 < x + 1 := by omega
          have hle : x + 1 ≤ p ^ 2 := by omega
          have heq : x + 1 = p ^ 2 := by
            rcases lt_or_eq_of_le hle with hlt | heq
            · have := Nat.eq_zero_of_dvd_of_lt hd hlt
              omega
            · exact heq
          exact hne2 (by omega)
    rw [hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
    · omega
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩

private lemma card_sieve_finset {r : ℕ} (hr : r = 1 ∨ r = 2) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ((Finset.range (∏ p ∈ s, p ^ 2)).filter fun x => ∀ p ∈ s, sieveCond r p x).card =
    ∏ p ∈ s, (p ^ 2 - r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hss : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hM_pos : 0 < ∏ q ∈ s, q ^ 2 :=
      Finset.prod_pos fun q hq => pow_pos (hss q hq).pos 2
    have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ s, q ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : p ≠ q := fun h => hps (h ▸ hq)
      exact ((Nat.coprime_primes hp (hss q hq)).mpr hqp).pow 2 2
    have hQ : ∀ x, (∀ q ∈ s, sieveCond r q (x % ∏ q ∈ s, q ^ 2)) ↔ (∀ q ∈ s, sieveCond r q x) := by
      intro x
      refine forall₂_congr fun q hq => ?_
      exact sieveCond_dvd_mod (Finset.dvd_prod_of_mem (fun q => q ^ 2) hq)
    have heq_pred : ∀ x, (∀ q ∈ insert p s, sieveCond r q x) ↔
        sieveCond r p x ∧ ∀ q ∈ s, sieveCond r q x := by
      intro x
      simp
    have hfilt : (Finset.range (p ^ 2 * ∏ q ∈ s, q ^ 2)).filter
        (fun x => ∀ q ∈ insert p s, sieveCond r q x) =
        (Finset.range (p ^ 2 * ∏ q ∈ s, q ^ 2)).filter
        (fun x => sieveCond r p x ∧ ∀ q ∈ s, sieveCond r q x) := by
      ext x
      simp only [Finset.mem_filter, heq_pred]
    have hstep := card_filter_range_mul_coprime (pow_pos hp.pos 2) hM_pos hcop
      (sieveCond r p) (fun x => ∀ q ∈ s, sieveCond r q x) (sieveCond_mod r p) hQ
    rw [hfilt]
    calc ((Finset.range (p ^ 2 * ∏ q ∈ s, q ^ 2)).filter
            fun x => sieveCond r p x ∧ ∀ q ∈ s, sieveCond r q x).card
        = ((Finset.range (p ^ 2)).filter (sieveCond r p)).card *
          ((Finset.range (∏ q ∈ s, q ^ 2)).filter fun x => ∀ q ∈ s, sieveCond r q x).card := by
            convert hstep
      _ = (p ^ 2 - r) * ∏ q ∈ s, (q ^ 2 - r) := by
            congr 1
            · convert card_filter_single_prime hr hp
            · convert ih hss

private lemma countUpTo_periodic_mul {M : ℕ} (hM : 0 < M) (Q : ℕ → Prop)
    (hper : ∀ x, Q (x % M) ↔ Q x) (q : ℕ) :
    countUpTo Q (q * M) = q * ((Finset.range M).filter Q).card := by
  unfold countUpTo
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : (Finset.range ((q + 1) * M)).filter (fun i => Q (i + 1)) =
        (Finset.range (q * M)).filter (fun i => Q (i + 1)) ∪
        ((Finset.range M).image (fun t => q * M + t)).filter (fun i => Q (i + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hi, hQi⟩
        by_cases hlt : i < q * M
        · exact Or.inl ⟨hlt, hQi⟩
        · exact Or.inr ⟨⟨i - q * M, by
            have hlt' : i < q * M + M := by nlinarith
            omega, by omega⟩, hQi⟩
      · rintro (⟨hi, hQi⟩ | ⟨⟨t, ht, rfl⟩, hQi⟩)
        · exact ⟨by nlinarith, hQi⟩
        · exact ⟨by nlinarith, hQi⟩
    have hdisj : Disjoint ((Finset.range (q * M)).filter fun i => Q (i + 1))
        (((Finset.range M).image fun t => q * M + t).filter fun i => Q (i + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi1 hi2
      obtain ⟨⟨t, ht, rfl⟩, _⟩ := hi2
      omega
    have hblock : (((Finset.range M).image fun t => q * M + t).filter fun i => Q (i + 1)).card =
        ((Finset.range M).filter Q).card := by
      refine Finset.card_bij (fun i _ => (i + 1) % M) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hi ⊢
        exact ⟨Nat.mod_lt _ hM, (hper (i + 1)).mpr hi.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hi₁ hi₂
        obtain ⟨⟨t₁, ht₁, rfl⟩, _⟩ := hi₁
        obtain ⟨⟨t₂, ht₂, rfl⟩, _⟩ := hi₂
        have hm : (t₁ + 1) % M = (t₂ + 1) % M := by
          simpa [Nat.add_mod, Nat.mul_mod_right, add_assoc] using heq
        have : t₁ = t₂ := by
          by_cases h1 : t₁ + 1 = M <;> by_cases h2 : t₂ + 1 = M
          · omega
          · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
          · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
        omega
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        set t : ℕ := if u = 0 then M - 1 else u - 1
        refine ⟨q * M + t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          have hmod : (q * M + t + 1) % M = u := by
            by_cases hu0 : u = 0
            · subst hu0
              simp only [t, ↓reduceIte]
              have heqM : q * M + (M - 1) + 1 = (q + 1) * M := by
                have h1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
                calc q * M + (M - 1) + 1 = q * M + (M - 1 + 1) := by ring
                  _ = q * M + M := by rw [h1]
                  _ = (q + 1) * M := by ring
              rw [heqM, Nat.mul_mod_left]
            · simp only [t, hu0, ↓reduceIte]
              have : q * M + (u - 1) + 1 = q * M + u := by omega
              rw [this, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt hu.1]
          exact ⟨⟨t, by dsimp [t]; split_ifs <;> omega, rfl⟩, (hper _).mp (hmod ▸ hu.2)⟩
        · by_cases hu0 : u = 0
          · subst hu0
            simp only [t, ↓reduceIte]
            have heqM : q * M + (M - 1) + 1 = (q + 1) * M := by
              have h1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
              calc q * M + (M - 1) + 1 = q * M + (M - 1 + 1) := by ring
                _ = q * M + M := by rw [h1]
                _ = (q + 1) * M := by ring
            rw [heqM, Nat.mul_mod_left]
          · simp only [t, hu0, ↓reduceIte]
            have : q * M + (u - 1) + 1 = q * M + u := by omega
            rw [this, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt hu.1]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hblock]
    ring

private lemma countUpTo_mono {P : ℕ → Prop} {x y : ℕ} (hxy : x ≤ y) :
    countUpTo P x ≤ countUpTo P y := by
  unfold countUpTo
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 hxy, hi.2⟩

private lemma countUpTo_periodic_bounds {M : ℕ} (hM : 0 < M) (Q : ℕ → Prop)
    (hper : ∀ x, Q (x % M) ↔ Q x) (x : ℕ) :
    let G := ((Finset.range M).filter Q).card
    (x : ℝ) * ((G : ℝ) / (M : ℝ)) - (M : ℝ) ≤ (countUpTo Q x : ℝ) ∧
    (countUpTo Q x : ℝ) ≤ (x : ℝ) * ((G : ℝ) / (M : ℝ)) + (M : ℝ) := by
  intro G
  have hGM : G ≤ M := by
    dsimp [G]
    calc ((Finset.range M).filter Q).card ≤ (Finset.range M).card := Finset.card_filter_le _ _
      _ = M := Finset.card_range M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set q := x / M
  have hlo_nat : q * M ≤ x := Nat.div_mul_le_self x M
  have hhi_nat : x ≤ (q + 1) * M := by
    have hlt := Nat.lt_div_mul_add hM (a := x)
    have heq : (q + 1) * M = x / M * M + M := by
      dsimp only [q]
      ring
    omega
  have hlo_c : q * G ≤ countUpTo Q x := by
    rw [← countUpTo_periodic_mul hM Q hper q]
    exact countUpTo_mono hlo_nat
  have hhi_c : countUpTo Q x ≤ (q + 1) * G := by
    rw [← countUpTo_periodic_mul hM Q hper (q + 1)]
    exact countUpTo_mono hhi_nat
  have hGM_r : (G : ℝ) ≤ (M : ℝ) := by exact_mod_cast hGM
  have hlo_r : (q : ℝ) * (M : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlo_nat
  have hhi_r : (x : ℝ) ≤ ((q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hhi_nat
  have hlo_cr : (q : ℝ) * (G : ℝ) ≤ (countUpTo Q x : ℝ) := by exact_mod_cast hlo_c
  have hhi_cr : (countUpTo Q x : ℝ) ≤ ((q : ℝ) + 1) * (G : ℝ) := by exact_mod_cast hhi_c
  constructor
  · have : (x : ℝ) * ((G : ℝ) / (M : ℝ)) ≤ ((q : ℝ) + 1) * (G : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hM_pos]
      nlinarith
    linarith
  · have : (q : ℝ) * (G : ℝ) ≤ (x : ℝ) * ((G : ℝ) / (M : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hM_pos]
      nlinarith
    linarith

private lemma sum_inv_sq_Ioc_le (P K : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Finset.Ioc P K, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  by_cases hPK : K ≤ P
  · have : Finset.Ioc P K = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  · have hPK' : P < K := Nat.lt_of_not_ge hPK
    have htele : ∀ m : ℕ, P ≤ m →
        ∑ n ∈ Finset.Ioc P m, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIoc : Finset.Ioc P (m + 1) = insert (m + 1) (Finset.Ioc P m) := by
          ext n
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.sum_insert (by simp)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            field_simp
            push_cast
            ring
          rw [this]
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          nlinarith
        linarith
    have := htele K (le_of_lt hPK')
    have hnn : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

private lemma one_sub_sum_le_prod {s : Finset ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ n ∈ s, 0 ≤ f n) (hf1 : ∀ n ∈ s, f n ≤ 1) :
    1 - ∑ n ∈ s, f n ≤ ∏ n ∈ s, (1 - f n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have ihs : 1 - ∑ n ∈ s, f n ≤ ∏ n ∈ s, (1 - f n) :=
      ih (fun n hn => hf0 n (Finset.mem_insert_of_mem hn))
         (fun n hn => hf1 n (Finset.mem_insert_of_mem hn))
    have hsum_nn : 0 ≤ ∑ n ∈ s, f n :=
      Finset.sum_nonneg fun n hn => hf0 n (Finset.mem_insert_of_mem hn)
    calc 1 - (f a + ∑ n ∈ s, f n)
        ≤ (1 - f a) * (1 - ∑ n ∈ s, f n) := by nlinarith
      _ ≤ (1 - f a) * ∏ n ∈ s, (1 - f n) :=
          mul_le_mul_of_nonneg_left ihs (by linarith)

private noncomputable def densitySeq (r P : ℕ) : ℝ :=
  ∏ p ∈ primesLe P, (1 - (r : ℝ) / (p : ℝ) ^ 2)

private lemma densitySeq_eq_div {r P : ℕ} (hr : r = 1 ∨ r = 2) :
    (((∏ p ∈ primesLe P, (p ^ 2 - r) : ℕ) : ℝ) /
      ((∏ p ∈ primesLe P, p ^ 2 : ℕ) : ℝ)) = densitySeq r P := by
  unfold densitySeq
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 4 ≤ p ^ 2 := by
    have := (Finset.mem_filter.mp hp).2.two_le
    nlinarith
  have hr_le : r ≤ p ^ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
    have : 0 < p ^ 2 := by omega
    exact_mod_cast this
  rw [Nat.cast_sub hr_le]
  push_cast
  rw [sub_div, div_self (ne_of_gt hp_pos)]

private lemma densitySeq_antitone {r : ℕ} (hr : r = 1 ∨ r = 2) : Antitone (densitySeq r) := by
  intro P₁ P₂ hP
  unfold densitySeq
  have hsub : primesLe P₁ ⊆ primesLe P₂ := by
    intro p hp
    simp only [primesLe, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have htail_le : ∏ p ∈ primesLe P₂ \ primesLe P₁, (1 - (r : ℝ) / (p : ℝ) ^ 2) ≤ 1 := by
    refine Finset.prod_le_one (fun p hp => ?_) (fun p _ => ?_)
    · have hp_mem := (Finset.mem_sdiff.mp hp).1
      have hp2 : 4 ≤ p ^ 2 := by
        have := (Finset.mem_filter.mp hp_mem).2.two_le
        nlinarith
      have hr_le : (r : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (show r ≤ p ^ 2 by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast (show 0 < p ^ 2 by omega)
      rw [sub_nonneg, div_le_one hp_pos]
      exact hr_le
    · have hp_nn : (0 : ℝ) ≤ (r : ℝ) / (p : ℝ) ^ 2 := by positivity
      linarith
  have hhead_nn : 0 ≤ ∏ p ∈ primesLe P₁, (1 - (r : ℝ) / (p : ℝ) ^ 2) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : 4 ≤ p ^ 2 := by
      have := (Finset.mem_filter.mp hp).2.two_le
      nlinarith
    have hr_le : (r : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (show r ≤ p ^ 2 by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast (show 0 < p ^ 2 by omega)
    rw [sub_nonneg, div_le_one hp_pos]
    exact hr_le
  nlinarith

private lemma densitySeq_lower_bound {r : ℕ} (hr : r = 1 ∨ r = 2) (P : ℕ) :
    (7 : ℝ) / 36 ≤ densitySeq r P := by
  have hle2 : densitySeq 2 P ≤ densitySeq r P := by
    unfold densitySeq
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : 4 ≤ p ^ 2 := by
        have := (Finset.mem_filter.mp hp).2.two_le
        nlinarith
      have : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (show 2 ≤ p ^ 2 by omega)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    · have hr2 : r ≤ 2 := by omega
      gcongr
  refine le_trans ?_ hle2
  unfold densitySeq
  have hbig : (7 : ℝ) / 36 ≤ ∏ p ∈ primesLe (max P 4), (1 - (2 : ℝ) / (p : ℝ) ^ 2) := by
    have hsplit : primesLe (max P 4) = ({2, 3} : Finset ℕ) ∪ (primesLe (max P 4)).filter (fun p => 5 ≤ p) := by
      ext p
      simp only [primesLe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hp⟩
        by_cases h5 : 5 ≤ p
        · exact Or.inr ⟨⟨hlt, hp⟩, h5⟩
        · have h2 := hp.two_le
          have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exfalso; norm_num at hp
      · rintro ((rfl | rfl) | ⟨⟨hlt, hp⟩, _⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, Nat.prime_three⟩
        · exact ⟨hlt, hp⟩
    have hdisj : Disjoint ({2, 3} : Finset ℕ) ((primesLe (max P 4)).filter (fun p => 5 ≤ p)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
      simp only [Finset.mem_filter] at hp2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hhead : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (2 : ℝ) / (p : ℝ) ^ 2) = 7 / 18 := by
      norm_num
    rw [hhead]
    have htail_sub : (primesLe (max P 4)).filter (fun p => 5 ≤ p) ⊆ Finset.Ioc 4 (max P 4) := by
      intro p hp
      simp only [primesLe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      omega
    have htail_prod : (1 : ℝ) / 2 ≤
        ∏ p ∈ (primesLe (max P 4)).filter (fun p => 5 ≤ p), (1 - (2 : ℝ) / (p : ℝ) ^ 2) := by
      have h1 : 1 - ∑ p ∈ (primesLe (max P 4)).filter (fun p => 5 ≤ p), (2 : ℝ) / (p : ℝ) ^ 2 ≤
          ∏ p ∈ (primesLe (max P 4)).filter (fun p => 5 ≤ p), (1 - (2 : ℝ) / (p : ℝ) ^ 2) := by
        apply one_sub_sum_le_prod
        · intro n _; positivity
        · intro n hn
          have hn5 : 5 ≤ n := (Finset.mem_filter.mp hn).2
          rw [div_le_one (by positivity)]
          exact_mod_cast (show 2 ≤ n ^ 2 by nlinarith)
      have hsum_le : ∑ p ∈ (primesLe (max P 4)).filter (fun p => 5 ≤ p), (2 : ℝ) / (p : ℝ) ^ 2 ≤
          2 * ∑ n ∈ Finset.Ioc 4 (max P 4), (1 : ℝ) / (n : ℝ) ^ 2 := by
        calc ∑ p ∈ (primesLe (max P 4)).filter (fun p => 5 ≤ p), (2 : ℝ) / (p : ℝ) ^ 2
            = 2 * ∑ p ∈ (primesLe (max P 4)).filter (fun p => 5 ≤ p), (1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ 2 * ∑ n ∈ Finset.Ioc 4 (max P 4), (1 : ℝ) / (n : ℝ) ^ 2 := by
              gcongr
      have hbound : ∑ n ∈ Finset.Ioc 4 (max P 4), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 4 :=
        sum_inv_sq_Ioc_le 4 (max P 4) (by norm_num)
      linarith
    linarith
  have hmono : densitySeq 2 (max P 4) ≤ densitySeq 2 P :=
    densitySeq_antitone (Or.inr rfl) (le_max_left P 4)
  unfold densitySeq at hmono
  linarith

private def targetProp (r n : ℕ) : Prop :=
  if r = 1 then Squarefree n else Squarefree n ∧ Squarefree (n + 1)

private lemma targetProp_imp_sieve {r P n : ℕ} (ht : targetProp r n) :
    ∀ p ∈ primesLe P, sieveCond r p n := by
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  unfold targetProp at ht
  unfold sieveCond
  split_ifs with hr
  · simp only [hr, ↓reduceIte] at ht
    intro hdvd
    have := (Nat.squarefree_iff_prime_squarefree.mp ht) p hprime
    exact this (by simpa [sq] using hdvd)
  · simp only [hr, ↓reduceIte] at ht
    constructor
    · intro hdvd
      have := (Nat.squarefree_iff_prime_squarefree.mp ht.1) p hprime
      exact this (by simpa [sq] using hdvd)
    · intro hdvd
      have := (Nat.squarefree_iff_prime_squarefree.mp ht.2) p hprime
      exact this (by simpa [sq] using hdvd)

private lemma card_dvd_filter_le (d x : ℕ) (hd : 0 < d) :
    ((Finset.range x).filter fun i => d ∣ i + 1).card ≤ x / d := by
  calc ((Finset.range x).filter fun i => d ∣ i + 1).card
      ≤ (Finset.Icc 1 (x / d)).card := by
        refine Finset.card_le_card_of_injOn (fun i => (i + 1) / d) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
          simp only [Finset.mem_coe, Finset.mem_Icc]
          constructor
          · exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hi.2) hd
          · exact Nat.div_le_div_right (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
          have h1 := Nat.div_mul_cancel hi₁.2
          have h2 := Nat.div_mul_cancel hi₂.2
          dsimp at heq
          rw [heq] at h1
          omega
    _ = x / d := by simp

private lemma card_dvd_succ_filter_le (d x : ℕ) (hd : 0 < d) :
    ((Finset.range x).filter fun i => d ∣ i + 2).card ≤ (x + 1) / d := by
  calc ((Finset.range x).filter fun i => d ∣ i + 2).card
      ≤ ((Finset.range (x + 1)).filter fun i => d ∣ i + 1).card := by
        refine Finset.card_le_card_of_injOn (fun i => i + 1) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact ⟨by omega, hi.2⟩
        · intro i₁ _ i₂ _ h
          dsimp at h
          omega
    _ ≤ (x + 1) / d := card_dvd_filter_le d (x + 1) hd

private lemma sieve_tail_bound {r P x : ℕ} (hr : r = 1 ∨ r = 2) (hP : 1 ≤ P) (hx : 1 ≤ x) :
    ((countUpTo (fun n => ∀ p ∈ primesLe P, sieveCond r p n) x : ℕ) : ℝ) -
      (countUpTo (targetProp r) x : ℝ) ≤ (2 * (r : ℝ)) * (x : ℝ) / (P : ℝ) := by
  set sS := (Finset.range x).filter fun i => ∀ p ∈ primesLe P, sieveCond r p (i + 1)
  set sT := (Finset.range x).filter fun i => targetProp r (i + 1)
  have hsub : sT ⊆ sS := by
    intro i hi
    simp only [sT, sS, Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, targetProp_imp_sieve hi.2⟩
  have hdiff_card : (sS.card : ℝ) - (sT.card : ℝ) = ((sS \ sT).card : ℝ) := by
    have := Finset.card_sdiff_of_subset hsub
    have hle : sT.card ≤ sS.card := Finset.card_le_card hsub
    have hcast : ((sS \ sT).card : ℝ) = (sS.card : ℝ) - (sT.card : ℝ) := by
      rw [this, Nat.cast_sub hle]
    exact hcast.symm
  have hS_eq : countUpTo (fun n => ∀ p ∈ primesLe P, sieveCond r p n) x = sS.card := by
    unfold countUpTo
    exact congrArg Finset.card (by ext i; simp [sS])
  have hT_eq : countUpTo (targetProp r) x = sT.card := by
    unfold countUpTo
    exact congrArg Finset.card (by ext i; simp [sT])
  rw [hS_eq, hT_eq, hdiff_card]
  have hcover : sS \ sT ⊆ (Finset.Ioc P (x + 1)).biUnion fun p =>
      (Finset.range x).filter fun i =>
        if r = 1 then p ^ 2 ∣ i + 1 else p ^ 2 ∣ i + 1 ∨ p ^ 2 ∣ i + 2 := by
    intro i hi
    simp only [Finset.mem_sdiff, sS, sT, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨⟨hix, hsieve⟩, hnt⟩ := hi
    have hnt' : ¬ targetProp r (i + 1) := fun ht => hnt ⟨hix, ht⟩
    rw [Finset.mem_biUnion]
    rcases hr with rfl | rfl
    · simp only [targetProp, ↓reduceIte] at hnt'
      rw [Nat.squarefree_iff_prime_squarefree] at hnt'
      push Not at hnt'
      obtain ⟨p, hprime, hdvd⟩ := hnt'
      have hp_sq : p ^ 2 ∣ i + 1 := by simpa [sq] using hdvd
      have hp_gt : P < p := by
        by_contra hle
        push Not at hle
        have hmem : p ∈ primesLe P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
        have hs := hsieve p hmem
        simp only [sieveCond, ↓reduceIte] at hs
        exact hs hp_sq
      have hp_le : p ≤ x + 1 := by
        have h1 : p ^ 2 ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hp_sq
        have := hprime.two_le
        nlinarith
      exact ⟨p, Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hix, by simpa using hp_sq⟩⟩
    · simp only [targetProp, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hnt'
      by_cases h1 : Squarefree (i + 1)
      · have h2 : ¬ Squarefree (i + 2) := fun hh => hnt' ⟨h1, hh⟩
        rw [Nat.squarefree_iff_prime_squarefree] at h2
        push Not at h2
        obtain ⟨p, hprime, hdvd⟩ := h2
        have hp_sq : p ^ 2 ∣ i + 2 := by simpa [sq] using hdvd
        have hp_gt : P < p := by
          by_contra hle
          push Not at hle
          have hmem : p ∈ primesLe P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
          have hs := hsieve p hmem
          simp only [sieveCond, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs
          exact hs.2 hp_sq
        have hp_le : p ≤ x + 1 := by
          have hle1 : p ^ 2 ≤ i + 2 := Nat.le_of_dvd (by omega) hp_sq
          have := hprime.two_le
          nlinarith
        exact ⟨p, Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hix, by simp [hp_sq]⟩⟩
      · rw [Nat.squarefree_iff_prime_squarefree] at h1
        push Not at h1
        obtain ⟨p, hprime, hdvd⟩ := h1
        have hp_sq : p ^ 2 ∣ i + 1 := by simpa [sq] using hdvd
        have hp_gt : P < p := by
          by_contra hle
          push Not at hle
          have hmem : p ∈ primesLe P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
          have hs := hsieve p hmem
          simp only [sieveCond, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs
          exact hs.1 hp_sq
        have hp_le : p ≤ x + 1 := by
          have hle1 : p ^ 2 ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hp_sq
          have := hprime.two_le
          nlinarith
        exact ⟨p, Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hix, by simp [hp_sq]⟩⟩
  have hcard_le : (sS \ sT).card ≤ ∑ p ∈ Finset.Ioc P (x + 1), r * ((x + 1) / p ^ 2) := by
    calc (sS \ sT).card
        ≤ ((Finset.Ioc P (x + 1)).biUnion fun p =>
            (Finset.range x).filter fun i =>
              if r = 1 then p ^ 2 ∣ i + 1 else p ^ 2 ∣ i + 1 ∨ p ^ 2 ∣ i + 2).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ p ∈ Finset.Ioc P (x + 1),
            ((Finset.range x).filter fun i =>
              if r = 1 then p ^ 2 ∣ i + 1 else p ^ 2 ∣ i + 1 ∨ p ^ 2 ∣ i + 2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.Ioc P (x + 1), r * ((x + 1) / p ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pos : 0 < p ^ 2 := by
            have := (Finset.mem_Ioc.mp hp).1
            exact pow_pos (by omega) 2
          rcases hr with rfl | rfl
          · simp only [↓reduceIte, one_mul]
            exact le_trans (card_dvd_filter_le (p ^ 2) x hp_pos) (Nat.div_le_div_right (Nat.le_succ x))
          · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            have hun : ((Finset.range x).filter fun i => p ^ 2 ∣ i + 1 ∨ p ^ 2 ∣ i + 2) =
                ((Finset.range x).filter fun i => p ^ 2 ∣ i + 1) ∪
                ((Finset.range x).filter fun i => p ^ 2 ∣ i + 2) := by
              ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
              tauto
            rw [hun]
            have ha : ((Finset.range x).filter fun i => p ^ 2 ∣ i + 1).card ≤ (x + 1) / p ^ 2 :=
              le_trans (card_dvd_filter_le (p ^ 2) x hp_pos) (Nat.div_le_div_right (Nat.le_succ x))
            have hb : ((Finset.range x).filter fun i => p ^ 2 ∣ i + 2).card ≤ (x + 1) / p ^ 2 :=
              card_dvd_succ_filter_le (p ^ 2) x hp_pos
            calc (((Finset.range x).filter fun i => p ^ 2 ∣ i + 1) ∪
                  ((Finset.range x).filter fun i => p ^ 2 ∣ i + 2)).card
                ≤ ((Finset.range x).filter fun i => p ^ 2 ∣ i + 1).card +
                  ((Finset.range x).filter fun i => p ^ 2 ∣ i + 2).card := Finset.card_union_le _ _
              _ ≤ 2 * ((x + 1) / p ^ 2) := by omega
  calc ((sS \ sT).card : ℝ)
      ≤ ∑ p ∈ Finset.Ioc P (x + 1), (r : ℝ) * (((x + 1) / p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ p ∈ Finset.Ioc P (x + 1), (r : ℝ) * ((x + 1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
          have hp1 : 0 < p := by
            have := (Finset.mem_Ioc.mp hp).1
            omega
          positivity
        gcongr
        exact_mod_cast Nat.cast_div_le (α := ℝ) (m := x + 1) (n := p ^ 2)
    _ = (r : ℝ) * (x + 1 : ℝ) * ∑ p ∈ Finset.Ioc P (x + 1), (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (r : ℝ) * (x + 1 : ℝ) * (1 / (P : ℝ)) := by
        have hsum := sum_inv_sq_Ioc_le P (x + 1) hP
        gcongr
    _ ≤ (2 * (r : ℝ)) * (x : ℝ) / (P : ℝ) := by
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
        rw [mul_one_div, div_le_div_iff_of_pos_right hP_pos]
        nlinarith

private lemma exists_density {r : ℕ} (hr : r = 1 ∨ r = 2) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun x : ℕ => (countUpTo (targetProp r) x : ℝ) / (x : ℝ)) atTop (𝓝 d) := by
  set d : ℝ := ⨅ P, densitySeq r P
  have hbdd : BddBelow (Set.range (densitySeq r)) := by
    refine ⟨(7 : ℝ) / 36, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact densitySeq_lower_bound hr P
  have hd_pos : 0 < d := by
    have : (7 : ℝ) / 36 ≤ d := le_ciInf (densitySeq_lower_bound hr)
    linarith
  have htend_seq : Tendsto (densitySeq r) atTop (𝓝 d) :=
    tendsto_atTop_ciInf (densitySeq_antitone hr) hbdd
  refine ⟨d, hd_pos, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨P₀, hP₀⟩ := (Metric.tendsto_atTop.mp htend_seq) (ε / 2) hε2
  obtain ⟨P₁, hP₁⟩ := exists_nat_gt ((2 * (r : ℝ)) / (ε / 2))
  set P : ℕ := max (max P₀ P₁) 1
  have hP_ge1 : 1 ≤ P := le_max_right _ _
  have hP_ge0 : P₀ ≤ P := le_trans (le_max_left P₀ P₁) (le_max_left _ _)
  have hP_ge1' : P₁ ≤ P := le_trans (le_max_right P₀ P₁) (le_max_left _ _)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hd_le_a : d ≤ densitySeq r P := ciInf_le hbdd P
  have ha_lt : densitySeq r P < d + ε / 2 := by
    have hdist := hP₀ P hP_ge0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hd_le_a)] at hdist
    linarith
  have htail_eps : (2 * (r : ℝ)) / (P : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hP_pos]
    have hP1_lt : (2 * (r : ℝ)) / (ε / 2) < (P : ℝ) :=
      lt_of_lt_of_le hP₁ (by exact_mod_cast hP_ge1')
    rw [div_lt_iff₀ hε2] at hP1_lt
    linarith
  set M : ℕ := ∏ p ∈ primesLe P, p ^ 2
  have hM_pos_nat : 0 < M :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt ((M : ℝ) / (ε / 2))
  refine ⟨max X₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right X₀ 1) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hMx : (M : ℝ) / (x : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hx_pos]
    have hlt : (M : ℝ) / (ε / 2) < (x : ℝ) :=
      lt_of_lt_of_le hX₀ (by exact_mod_cast (le_trans (le_max_left X₀ 1) hx))
    rw [div_lt_iff₀ hε2] at hlt
    linarith
  let Q : ℕ → Prop := fun n => ∀ p ∈ primesLe P, sieveCond r p n
  have hper : ∀ n, Q (n % M) ↔ Q n := fun n =>
    forall₂_congr fun p hp => sieveCond_dvd_mod (Finset.dvd_prod_of_mem (fun q => q ^ 2) hp)
  have hG_card : ((Finset.range M).filter Q).card = ∏ p ∈ primesLe P, (p ^ 2 - r) :=
    card_sieve_finset hr (primesLe P) fun p hp => (Finset.mem_filter.mp hp).2
  have hG_div : (((Finset.range M).filter Q).card : ℝ) / (M : ℝ) = densitySeq r P := by
    rw [hG_card]
    exact densitySeq_eq_div hr
  obtain ⟨hb_lo, hb_hi⟩ := countUpTo_periodic_bounds hM_pos_nat Q hper x
  have hb_lo' : (x : ℝ) * densitySeq r P - (M : ℝ) ≤ (countUpTo Q x : ℝ) := by
    calc (x : ℝ) * densitySeq r P - (M : ℝ)
        = (x : ℝ) * ((((Finset.range M).filter Q).card : ℝ) / (M : ℝ)) - (M : ℝ) := by
          rw [← hG_div]
      _ ≤ (countUpTo Q x : ℝ) := by convert hb_lo
  have hb_hi' : (countUpTo Q x : ℝ) ≤ (x : ℝ) * densitySeq r P + (M : ℝ) := by
    calc (countUpTo Q x : ℝ)
        ≤ (x : ℝ) * ((((Finset.range M).filter Q).card : ℝ) / (M : ℝ)) + (M : ℝ) := by
          convert hb_hi
      _ = (x : ℝ) * densitySeq r P + (M : ℝ) := by
          rw [← hG_div]
  clear hb_lo hb_hi
  have htarget_le_sieve : (countUpTo (targetProp r) x : ℝ) ≤ (countUpTo Q x : ℝ) := by
    exact_mod_cast Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, targetProp_imp_sieve hi.2⟩
  have htail := sieve_tail_bound hr hP_ge1 hx1
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : (x : ℝ) * (densitySeq r P - (2 * (r : ℝ)) / (P : ℝ)) - (M : ℝ) ≤
        (countUpTo (targetProp r) x : ℝ) := by
      have : (2 * (r : ℝ)) * (x : ℝ) / (P : ℝ) = (x : ℝ) * ((2 * (r : ℝ)) / (P : ℝ)) := by ring
      linarith
    have h2 : densitySeq r P - (2 * (r : ℝ)) / (P : ℝ) - (M : ℝ) / (x : ℝ) ≤
        (countUpTo (targetProp r) x : ℝ) / (x : ℝ) := by
      rw [le_div_iff₀ hx_pos]
      have : (densitySeq r P - (2 * (r : ℝ)) / (P : ℝ) - (M : ℝ) / (x : ℝ)) * (x : ℝ) =
          (x : ℝ) * (densitySeq r P - (2 * (r : ℝ)) / (P : ℝ)) - (M : ℝ) := by
        field_simp
      linarith
    linarith
  · have h1 : (countUpTo (targetProp r) x : ℝ) / (x : ℝ) ≤
        densitySeq r P + (M : ℝ) / (x : ℝ) := by
      rw [div_le_iff₀ hx_pos]
      have : (densitySeq r P + (M : ℝ) / (x : ℝ)) * (x : ℝ) =
          (x : ℝ) * densitySeq r P + (M : ℝ) := by
        field_simp
      linarith
    linarith

private lemma n1_f_eq_countUpTo (x : ℕ) :
    N₁ (X * (X + 1)) x = countUpTo (targetProp 2) x := by
  unfold N₁ countUpTo targetProp
  congr 1
  ext i
  simp only [Finset.mem_filter, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  have heval : ((X * (X + 1)).eval ((i + 1 : ℕ) : ℤ)).toNat = (i + 1) * (i + 1 + 1) := by
    simp only [eval_mul, eval_add, eval_X, eval_one]
    have h1 : (((i + 1 : ℕ) : ℤ) * (((i + 1 : ℕ) : ℤ) + 1)) = (((i + 1) * (i + 1 + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  rw [heval, squarefree_mul_consecutive_iff (i + 1)]

private lemma n2_X_eq_countUpTo (x : ℕ) :
    N₂ X x = countUpTo (targetProp 1) x := by
  unfold N₂ countUpTo targetProp
  congr 1
  ext i
  simp only [Finset.mem_filter, ↓reduceIte]
  constructor
  · rintro ⟨hi, hsq, _⟩
    exact ⟨hi, hsq⟩
  · rintro ⟨hi, hsq⟩
    exact ⟨hi, hsq, i + 1, Nat.succ_pos i, by simp⟩

end OMA.P_mo_159296_c2

open OMA.P_mo_159296_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_159296_c2.main := by
  refine ⟨part1, part2, part3, ?_⟩
  obtain ⟨δ, hδ_pos, hδ_tend⟩ := exists_density (r := 1) (Or.inl rfl)
  obtain ⟨c, hc_pos, hc_tend⟩ := exists_density (r := 2) (Or.inr rfl)
  have hN1_tend : Tendsto (fun x : ℕ => (N₁ (X * (X + 1)) x : ℝ) / (x : ℝ)) atTop (𝓝 c) := by
    simpa [n1_f_eq_countUpTo] using hc_tend
  have hN2_tend : Tendsto (fun x : ℕ => (N₂ (X * (X + 1)) x : ℝ) / Real.sqrt (x : ℝ))
      atTop (𝓝 c) := by
    have hcomp : Tendsto (fun x : ℕ => (N₁ (X * (X + 1)) (triRoot x) : ℝ) / (triRoot x : ℝ))
        atTop (𝓝 c) := hN1_tend.comp triRoot_tendsto_atTop
    have hmul : Tendsto (fun x : ℕ =>
        ((N₁ (X * (X + 1)) (triRoot x) : ℝ) / (triRoot x : ℝ)) *
        ((triRoot x : ℝ) / Real.sqrt (x : ℝ))) atTop (𝓝 (c * 1)) :=
      hcomp.mul tendsto_triRoot_div_sqrt
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [triRoot_tendsto_atTop.eventually_ge_atTop (1 : ℕ)] with x hx
    rw [n2_f_eq_n1_f x]
    have hm_ne : (triRoot x : ℝ) ≠ 0 := by exact_mod_cast (show triRoot x ≠ 0 by omega)
    field_simp [hm_ne]
  have hN3_tend : Tendsto (fun x : ℕ => (N₃ (X * (X + 1)) x : ℝ) / (x : ℝ)) atTop (𝓝 δ) := by
    have hN2X : Tendsto (fun x : ℕ => (N₂ X x : ℝ) / (x : ℝ)) atTop (𝓝 δ) := by
      simpa [n2_X_eq_countUpTo] using hδ_tend
    have hsub : Tendsto (fun x : ℕ => (N₂ X x : ℝ) / (x : ℝ) - 1 / (x : ℝ)) atTop (𝓝 (δ - 0)) :=
      hN2X.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have h3 : (N₃ (X * (X + 1)) x : ℝ) = (N₂ X x : ℝ) - 1 := by
      have := part3 x (by omega)
      have hcast : (N₃ (X * (X + 1)) x : ℝ) + 1 = (N₂ X x : ℝ) := by exact_mod_cast this
      linarith
    rw [h3, sub_div]
  refine ⟨c, δ, hc_pos, hδ_pos, hN1_tend, hN2_tend, hN3_tend, ?_⟩
  have hratio : Tendsto (fun x : ℕ =>
      ((N₃ (X * (X + 1)) x : ℝ) / (x : ℝ)) /
      ((N₂ (X * (X + 1)) x : ℝ) / Real.sqrt (x : ℝ))) atTop (𝓝 (δ / c)) :=
    hN3_tend.div hN2_tend (ne_of_gt hc_pos)
  have hsqrt : Tendsto (fun x : ℕ => Real.sqrt (x : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun x : ℕ =>
      (((N₃ (X * (X + 1)) x : ℝ) / (x : ℝ)) /
        ((N₂ (X * (X + 1)) x : ℝ) / Real.sqrt (x : ℝ))) * Real.sqrt (x : ℝ))
      atTop atTop :=
    Filter.Tendsto.pos_mul_atTop (div_pos hδ_pos hc_pos) hratio hsqrt
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hN2_tend.eventually (lt_mem_nhds hc_pos)] with x hx hpos
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hs_pos : (0 : ℝ) < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hN2_ne : (N₂ (X * (X + 1)) x : ℝ) ≠ 0 := by
    have : 0 < (N₂ (X * (X + 1)) x : ℝ) := (div_pos_iff_of_pos_right hs_pos).mp hpos
    exact ne_of_gt this
  have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt (le_of_lt hx_pos)
  field_simp [ne_of_gt hx_pos, ne_of_gt hs_pos, hN2_ne]
  nlinarith [hsq]
