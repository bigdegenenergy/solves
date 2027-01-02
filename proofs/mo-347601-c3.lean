import OMAStatements.S_mo_347601_c3

namespace OMA.P_mo_347601_c3

open Finset Polynomial OMA.S_mo_347601_c3
open scoped commutatorElement

/-!
Part 1: Secular equation, factorization, interlacing, bounds, and bisection.
-/

lemma polyP_eq_sub {n : ℕ} (α β : Fin n → ℝ) (x t : ℝ) :
    polyP α β x t =
      (n : ℝ) * ∏ j, (β j - t) - (1 / x) * ∑ i, α i * ∏ j ∈ univ.erase i, (β j - t) := by
  unfold polyP
  have h1 : ∀ i : Fin n,
      (β i - α i / x - t) * ∏ j ∈ univ.erase i, (β j - t) =
        (∏ j, (β j - t)) - (1 / x) * (α i * ∏ j ∈ univ.erase i, (β j - t)) := by
    intro i
    have hm : (β i - t) * ∏ j ∈ univ.erase i, (β j - t) = ∏ j, (β j - t) :=
      Finset.mul_prod_erase univ (fun j => β j - t) (mem_univ i)
    calc (β i - α i / x - t) * ∏ j ∈ univ.erase i, (β j - t)
        = (β i - t) * (∏ j ∈ univ.erase i, (β j - t)) -
            (α i / x) * (∏ j ∈ univ.erase i, (β j - t)) := by ring
      _ = (∏ j, (β j - t)) - (1 / x) * (α i * ∏ j ∈ univ.erase i, (β j - t)) := by
            rw [hm]; ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

lemma polyP_eq_mul_secular {n : ℕ} (α β : Fin n → ℝ) (x t : ℝ)
    (ht : ∀ i, t ≠ β i) :
    polyP α β x t =
      (∏ j, (β j - t)) * ((n : ℝ) - (1 / x) * ∑ i, α i / (β i - t)) := by
  rw [polyP_eq_sub]
  have hsum : ∑ i, α i * ∏ j ∈ univ.erase i, (β j - t) =
      (∏ j, (β j - t)) * ∑ i, α i / (β i - t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hne : β i - t ≠ 0 := sub_ne_zero.mpr (ht i).symm
    have hm : (β i - t) * ∏ j ∈ univ.erase i, (β j - t) = ∏ j, (β j - t) :=
      Finset.mul_prod_erase univ (fun j => β j - t) (mem_univ i)
    rw [← hm]
    field_simp
  rw [hsum]
  ring

lemma secular_iff {n : ℕ} (α β : Fin n → ℝ) (x t : ℝ) (hx : 0 < x)
    (ht : ∀ i, t ≠ β i) :
    polyP α β x t = 0 ↔ ∑ i, α i / (β i - t) = (n : ℝ) * x := by
  rw [polyP_eq_mul_secular α β x t ht, mul_eq_zero]
  have hprod : (∏ j, (β j - t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht j).symm
  simp only [hprod, false_or]
  have hxne : x ≠ 0 := hx.ne'
  constructor
  · intro h
    have h1 : (1 / x) * ∑ i, α i / (β i - t) = (n : ℝ) := by linarith
    have h2 := congr_arg (· * x) h1
    field_simp at h2
    linarith
  · intro h
    rw [h]
    field_simp
    ring

lemma card_distinctBeta_pos {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) :
    0 < (distinctBeta β).card := by
  apply Finset.card_pos.mpr
  exact ⟨β ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, mem_univ _, rfl⟩⟩

lemma multBeta_pos {n : ℕ} (β : Fin n → ℝ) (k : Fin (distinctBeta β).card) :
    0 < multBeta β k := by
  unfold multBeta
  apply Finset.card_pos.mpr
  have hmem : sortedBeta β k ∈ distinctBeta β := Finset.orderEmbOfFin_mem _ rfl k
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩

lemma weightBeta_pos {n : ℕ} (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (k : Fin (distinctBeta β).card) :
    0 < weightBeta α β k := by
  unfold weightBeta
  have hne : (univ.filter fun i => β i = sortedBeta β k).Nonempty :=
    Finset.card_pos.mp (multBeta_pos β k)
  exact Finset.sum_pos (fun i _ => hα i) hne

lemma sum_weightBeta {n : ℕ} (α β : Fin n → ℝ) :
    ∑ k, weightBeta α β k = ∑ i, α i := by
  unfold weightBeta
  have h1 : ∑ b ∈ distinctBeta β, ∑ i ∈ univ.filter (fun i => β i = b), α i = ∑ i, α i :=
    Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem β (mem_univ i)) α
  rw [← h1]
  have h2 : distinctBeta β = univ.image (sortedBeta β) :=
    (Finset.image_orderEmbOfFin_univ (distinctBeta β) rfl).symm
  conv_rhs => rw [h2]
  rw [Finset.sum_image (fun a _ b _ h => (sortedBeta β).injective h)]

lemma prod_beta_eq {n : ℕ} (β : Fin n → ℝ) (t : ℝ) :
    ∏ j, (β j - t) = ∏ k, (sortedBeta β k - t) ^ multBeta β k := by
  have h1 : ∏ b ∈ distinctBeta β, ∏ j ∈ univ.filter (fun j => β j = b), (β j - t) =
      ∏ j, (β j - t) :=
    Finset.prod_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem β (mem_univ i)) _
  rw [← h1]
  have h2 : distinctBeta β = univ.image (sortedBeta β) :=
    (Finset.image_orderEmbOfFin_univ (distinctBeta β) rfl).symm
  conv_lhs => rw [h2]
  rw [Finset.prod_image (fun a _ b _ h => (sortedBeta β).injective h)]
  apply Finset.prod_congr rfl
  intro k _
  have hc : ∀ j ∈ univ.filter (fun j => β j = sortedBeta β k), β j - t = sortedBeta β k - t := by
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.prod_congr rfl hc, Finset.prod_const]
  rfl

lemma sum_secular_eq {n : ℕ} (α β : Fin n → ℝ) (t : ℝ) :
    ∑ i, α i / (β i - t) = ∑ k, weightBeta α β k / (sortedBeta β k - t) := by
  have h1 : ∑ b ∈ distinctBeta β, ∑ i ∈ univ.filter (fun i => β i = b), α i / (β i - t) =
      ∑ i, α i / (β i - t) :=
    Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem β (mem_univ i)) _
  rw [← h1]
  have h2 : distinctBeta β = univ.image (sortedBeta β) :=
    (Finset.image_orderEmbOfFin_univ (distinctBeta β) rfl).symm
  conv_lhs => rw [h2]
  rw [Finset.sum_image (fun a _ b _ h => (sortedBeta β).injective h)]
  apply Finset.sum_congr rfl
  intro k _
  have hc : ∀ i ∈ univ.filter (fun i => β i = sortedBeta β k),
      α i / (β i - t) = α i / (sortedBeta β k - t) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_div]
  rfl

lemma reducedQ_eq_mul_secular {n : ℕ} (α β : Fin n → ℝ) (x t : ℝ)
    (ht : ∀ k, t ≠ sortedBeta β k) :
    reducedQ α β x t =
      (∏ k, (sortedBeta β k - t)) *
        ((n : ℝ) - (1 / x) * ∑ k, weightBeta α β k / (sortedBeta β k - t)) := by
  unfold reducedQ
  dsimp only
  have hsum : ∑ k, weightBeta α β k * ∏ l ∈ univ.erase k, (sortedBeta β l - t) =
      (∏ l, (sortedBeta β l - t)) * ∑ k, weightBeta α β k / (sortedBeta β k - t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hne : sortedBeta β k - t ≠ 0 := sub_ne_zero.mpr (ht k).symm
    have hm : (sortedBeta β k - t) * ∏ l ∈ univ.erase k, (sortedBeta β l - t) =
        ∏ l, (sortedBeta β l - t) :=
      Finset.mul_prod_erase univ (fun l => sortedBeta β l - t) (mem_univ k)
    rw [← hm]
    field_simp
  rw [hsum]
  ring

lemma polyP_eq_mul_reducedQ {n : ℕ} (α β : Fin n → ℝ) (x t : ℝ) :
    polyP α β x t =
      (∏ k, (sortedBeta β k - t) ^ (multBeta β k - 1)) * reducedQ α β x t := by
  let f := fun s : ℝ => polyP α β x s
  let g := fun s : ℝ => (∏ k, (sortedBeta β k - s) ^ (multBeta β k - 1)) * reducedQ α β x s
  have hcf : Continuous f := by unfold f polyP; fun_prop
  have hcg : Continuous g := by unfold g reducedQ; fun_prop
  have hc := isClosed_eq hcf hcg
  have dens := (Set.finite_range β).countable.dense_compl ℝ
  suffices hs : (Set.range β)ᶜ ⊆ {s | f s = g s} from closure_minimal hs hc (dens t)
  intro s hs
  change f s = g s
  have hts : ∀ i, s ≠ β i := fun i e => hs ⟨i, e.symm⟩
  have htk : ∀ k, s ≠ sortedBeta β k := by
    intro k e
    have hmem : sortedBeta β k ∈ distinctBeta β := Finset.orderEmbOfFin_mem _ rfl k
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hts i (e.trans hi.symm)
  dsimp only [f, g]
  rw [polyP_eq_mul_secular α β x s hts, reducedQ_eq_mul_secular α β x s htk,
    sum_secular_eq, prod_beta_eq]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have hpos := multBeta_pos β k
  conv_lhs => rw [show multBeta β k = (multBeta β k - 1) + 1 by omega]
  rw [pow_succ]

lemma reducedQ_at_bracketL_zero {n : ℕ} (hn : 0 < n) (α β : Fin n → ℝ) (x : ℝ)
    (hα : ∀ i, 0 < α i) (hx : 0 < x) :
    0 ≤ reducedQ α β x (bracketL α β x ⟨0, card_distinctBeta_pos hn β⟩) := by
  let k0 : Fin (distinctBeta β).card := ⟨0, card_distinctBeta_pos hn β⟩
  let t := bracketL α β x k0
  have hS_pos : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hn⟩, mem_univ _⟩
  have hnx_pos : 0 < (n : ℝ) * x := by positivity
  have ht_def : t = sortedBeta β k0 - (∑ i, α i) / ((n : ℝ) * x) := by
    simp [t, bracketL, k0]
  have hdiff0 : sortedBeta β k0 - t = (∑ i, α i) / ((n : ℝ) * x) := by linarith
  have hdiff_ge : ∀ k, sortedBeta β k0 - t ≤ sortedBeta β k - t := by
    intro k
    have hk : k0 ≤ k := Fin.mk_le_mk.mpr (Nat.zero_le k.val)
    linarith [(sortedBeta β).monotone hk]
  have hdiff_pos : ∀ k, 0 < sortedBeta β k - t := by
    intro k
    have : 0 < sortedBeta β k0 - t := by rw [hdiff0]; positivity
    linarith [hdiff_ge k]
  have htk : ∀ k, t ≠ sortedBeta β k := fun k h => by linarith [hdiff_pos k]
  rw [reducedQ_eq_mul_secular α β x t htk]
  apply mul_nonneg (Finset.prod_nonneg fun k _ => (hdiff_pos k).le)
  have hsum_le : ∑ k, weightBeta α β k / (sortedBeta β k - t) ≤ (n : ℝ) * x := by
    calc ∑ k, weightBeta α β k / (sortedBeta β k - t)
        ≤ ∑ k, weightBeta α β k / (sortedBeta β k0 - t) := by
          apply Finset.sum_le_sum
          intro k _
          exact div_le_div_of_nonneg_left (weightBeta_pos α β hα k).le
            (by rw [hdiff0]; positivity) (hdiff_ge k)
      _ = (∑ k, weightBeta α β k) / (sortedBeta β k0 - t) := (Finset.sum_div _ _ _).symm
      _ = (∑ i, α i) / ((∑ i, α i) / ((n : ℝ) * x)) := by rw [sum_weightBeta, hdiff0]
      _ = (n : ℝ) * x := by field_simp
  have h1 : (1 / x) * ∑ k, weightBeta α β k / (sortedBeta β k - t) ≤ (1 / x) * ((n : ℝ) * x) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have h2 : (1 / x) * ((n : ℝ) * x) = (n : ℝ) := by field_simp
  linarith

lemma reducedQ_at_bracketU_zero {n : ℕ} (hn : 0 < n) (α β : Fin n → ℝ) (x : ℝ)
    (hα : ∀ i, 0 < α i) (hx : 0 < x) :
    reducedQ α β x (bracketU α β x ⟨0, card_distinctBeta_pos hn β⟩) ≤ 0 := by
  let k0 : Fin (distinctBeta β).card := ⟨0, card_distinctBeta_pos hn β⟩
  let t := bracketU α β x k0
  have hA0_pos : 0 < weightBeta α β k0 := weightBeta_pos α β hα k0
  have hnx_pos : 0 < (n : ℝ) * x := by positivity
  have ht_def : t = sortedBeta β k0 - weightBeta α β k0 / ((n : ℝ) * x) := by
    simp [t, bracketU, k0]
  have hdiff0 : sortedBeta β k0 - t = weightBeta α β k0 / ((n : ℝ) * x) := by linarith
  have hdiff_pos : ∀ k, 0 < sortedBeta β k - t := by
    intro k
    have hk : k0 ≤ k := Fin.mk_le_mk.mpr (Nat.zero_le k.val)
    have : 0 < sortedBeta β k0 - t := by rw [hdiff0]; positivity
    linarith [(sortedBeta β).monotone hk]
  have htk : ∀ k, t ≠ sortedBeta β k := fun k h => by linarith [hdiff_pos k]
  rw [reducedQ_eq_mul_secular α β x t htk]
  apply mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun k _ => (hdiff_pos k).le)
  have hsum_ge : (n : ℝ) * x ≤ ∑ k, weightBeta α β k / (sortedBeta β k - t) := by
    have hsingle : weightBeta α β k0 / (sortedBeta β k0 - t) ≤
        ∑ k, weightBeta α β k / (sortedBeta β k - t) :=
      Finset.single_le_sum (fun k _ => div_nonneg (weightBeta_pos α β hα k).le (hdiff_pos k).le)
        (mem_univ k0)
    have heq : weightBeta α β k0 / (sortedBeta β k0 - t) = (n : ℝ) * x := by
      rw [hdiff0]; field_simp
    linarith
  have h1 : (1 / x) * ((n : ℝ) * x) ≤ (1 / x) * ∑ k, weightBeta α β k / (sortedBeta β k - t) :=
    mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have h2 : (1 / x) * ((n : ℝ) * x) = (n : ℝ) := by field_simp
  linarith

lemma sign_reducedQ_at_pole {n : ℕ} (α β : Fin n → ℝ) (x : ℝ)
    (hα : ∀ i, 0 < α i) (hx : 0 < x) (j : Fin (distinctBeta β).card) :
    0 < (-1 : ℝ) ^ (j.val + 1) * reducedQ α β x (sortedBeta β j) := by
  have hval : reducedQ α β x (sortedBeta β j) =
      -(1 / x) * (weightBeta α β j * ∏ l ∈ univ.erase j, (sortedBeta β l - sortedBeta β j)) := by
    unfold reducedQ
    dsimp only
    have hprod0 : ∏ k, (sortedBeta β k - sortedBeta β j) = 0 :=
      Finset.prod_eq_zero (mem_univ j) (sub_self _)
    rw [hprod0, mul_zero, zero_sub]
    have hsum : ∑ k, weightBeta α β k * ∏ l ∈ univ.erase k, (sortedBeta β l - sortedBeta β j) =
        weightBeta α β j * ∏ l ∈ univ.erase j, (sortedBeta β l - sortedBeta β j) := by
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        have hmem : j ∈ univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, mem_univ j⟩
        rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
      · intro h; exact absurd (mem_univ j) h
    rw [hsum]; ring
  rw [hval]
  -- Split univ.erase j into {l | l < j} and {l | j < l}
  let L := univ.filter (fun l : Fin (distinctBeta β).card => l < j)
  let R := univ.filter (fun l : Fin (distinctBeta β).card => j < l)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro l hl hr
    have h1 := (Finset.mem_filter.mp hl).2
    have h2 := (Finset.mem_filter.mp hr).2
    exact lt_asymm h1 h2
  have hunion : univ.erase j = L ∪ R := by
    ext l
    simp only [Finset.mem_erase, mem_univ, and_true, Finset.mem_union, L, R, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hcardL : L.card = j.val := by
    have heq : L = Finset.Iio j := by ext l; simp [L]
    rw [heq, Fin.card_Iio]
  have hprodL : ∏ l ∈ L, (sortedBeta β l - sortedBeta β j) =
      (-1 : ℝ) ^ j.val * ∏ l ∈ L, (sortedBeta β j - sortedBeta β l) := by
    have hneg : ∀ l ∈ L, sortedBeta β l - sortedBeta β j = (-1 : ℝ) * (sortedBeta β j - sortedBeta β l) := by
      intro l _; ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, hcardL]
  rw [hunion, Finset.prod_union hdisj, hprodL]
  have hsign : (-1 : ℝ) ^ (j.val + 1) * (-(1 / x) * (weightBeta α β j *
      ((-1 : ℝ) ^ j.val * (∏ l ∈ L, (sortedBeta β j - sortedBeta β l)) *
        ∏ l ∈ R, (sortedBeta β l - sortedBeta β j)))) =
      (1 / x) * weightBeta α β j *
        (∏ l ∈ L, (sortedBeta β j - sortedBeta β l)) *
        (∏ l ∈ R, (sortedBeta β l - sortedBeta β j)) := by
    have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ (j.val + 1) * (-(1 / x) * (weightBeta α β j *
          ((-1 : ℝ) ^ j.val * (∏ l ∈ L, (sortedBeta β j - sortedBeta β l)) *
            ∏ l ∈ R, (sortedBeta β l - sortedBeta β j))))
        = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) *
            ((1 / x) * weightBeta α β j *
              (∏ l ∈ L, (sortedBeta β j - sortedBeta β l)) *
              (∏ l ∈ R, (sortedBeta β l - sortedBeta β j))) := by rw [pow_succ]; ring
      _ = _ := by rw [hsq, one_mul]
  rw [hsign]
  have hLpos : 0 < ∏ l ∈ L, (sortedBeta β j - sortedBeta β l) := by
    apply Finset.prod_pos
    intro l hl
    exact sub_pos.mpr ((sortedBeta β).strictMono (Finset.mem_filter.mp hl).2)
  have hRpos : 0 < ∏ l ∈ R, (sortedBeta β l - sortedBeta β j) := by
    apply Finset.prod_pos
    intro l hl
    exact sub_pos.mpr ((sortedBeta β).strictMono (Finset.mem_filter.mp hl).2)
  have hApos := weightBeta_pos α β hα j
  positivity

lemma exists_roots_reducedQ {n : ℕ} (hn : 0 < n) (α β : Fin n → ℝ) (x : ℝ)
    (hα : ∀ i, 0 < α i) (hx : 0 < x) :
    ∃ r : Fin (distinctBeta β).card → ℝ,
      (∀ k, reducedQ α β x (r k) = 0) ∧
      (∀ k, bracketL α β x k ≤ r k ∧ r k ≤ bracketU α β x k ∧ r k < sortedBeta β k ∧
        (∀ h : 0 < k.val, sortedBeta β ⟨k.val - 1, by omega⟩ < r k)) := by
  have hex : ∀ k : Fin (distinctBeta β).card, ∃ t : ℝ,
      reducedQ α β x t = 0 ∧
      bracketL α β x k ≤ t ∧ t ≤ bracketU α β x k ∧ t < sortedBeta β k ∧
      (∀ h : 0 < k.val, sortedBeta β ⟨k.val - 1, by omega⟩ < t) := by
    intro k
    have hcont : Continuous (reducedQ α β x) := by unfold reducedQ; fun_prop
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, card_distinctBeta_pos hn β⟩ := Fin.ext hk0
      subst hkeq
      have hL := reducedQ_at_bracketL_zero hn α β x hα hx
      have hU := reducedQ_at_bracketU_zero hn α β x hα hx
      have hLU : bracketL α β x ⟨0, card_distinctBeta_pos hn β⟩ ≤
          bracketU α β x ⟨0, card_distinctBeta_pos hn β⟩ := by
        simp only [bracketL, bracketU, ↓reduceDIte, ↓reduceIte]
        have hAle : weightBeta α β ⟨0, card_distinctBeta_pos hn β⟩ ≤ ∑ i, α i := by
          rw [← sum_weightBeta α β]
          exact Finset.single_le_sum (fun l _ => (weightBeta_pos α β hα l).le) (mem_univ _)
        have hnx : 0 < (n : ℝ) * x := by positivity
        linarith [div_le_div_of_nonneg_right hAle hnx.le]
      have hmem : (0 : ℝ) ∈ Set.Icc (reducedQ α β x (bracketU α β x ⟨0, card_distinctBeta_pos hn β⟩))
          (reducedQ α β x (bracketL α β x ⟨0, card_distinctBeta_pos hn β⟩)) := ⟨hU, hL⟩
      obtain ⟨t, ⟨htL, htU⟩, ht0⟩ := intermediate_value_Icc' hLU hcont.continuousOn hmem
      refine ⟨t, ht0, htL, htU, ?_, fun h => by omega⟩
      have hU_lt : bracketU α β x ⟨0, card_distinctBeta_pos hn β⟩ <
          sortedBeta β ⟨0, card_distinctBeta_pos hn β⟩ := by
        simp only [bracketU, ↓reduceIte]
        have hA0 := weightBeta_pos α β hα ⟨0, card_distinctBeta_pos hn β⟩
        have hnx : 0 < (n : ℝ) * x := by positivity
        linarith [div_pos hA0 hnx]
      linarith
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      let k' : Fin (distinctBeta β).card := ⟨k.val - 1, by omega⟩
      have hlt : sortedBeta β k' < sortedBeta β k :=
        (sortedBeta β).strictMono (by simp [Fin.lt_def, k']; omega)
      let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ k.val * reducedQ α β x t
      have hf_cont : Continuous f := by unfold f; fun_prop
      have hfL : 0 < f (sortedBeta β k') := by
        dsimp only [f]
        have h1 := sign_reducedQ_at_pole α β x hα hx k'
        have hkeq : k'.val + 1 = k.val := by simp [k']; omega
        rwa [hkeq] at h1
      have hfU : f (sortedBeta β k) < 0 := by
        dsimp only [f]
        have h1 := sign_reducedQ_at_pole α β x hα hx k
        rw [pow_succ] at h1
        linarith
      obtain ⟨t, ⟨htL, htU⟩, hft0⟩ :=
        intermediate_value_Icc' hlt.le hf_cont.continuousOn ⟨hfU.le, hfL.le⟩
      have ht_ne_L : t ≠ sortedBeta β k' := fun h => by rw [h] at hft0; linarith
      have ht_ne_U : t ≠ sortedBeta β k := fun h => by rw [h] at hft0; linarith
      have hQ0 : reducedQ α β x t = 0 := by
        dsimp only [f] at hft0
        have hne : (-1 : ℝ) ^ k.val ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hft0).resolve_left hne
      have hbrL : bracketL α β x k = sortedBeta β k' := by simp [bracketL, hk0, k']
      have hbrU : bracketU α β x k = sortedBeta β k := by simp [bracketU, hk0]
      refine ⟨t, hQ0, by rw [hbrL]; exact htL, by rw [hbrU]; exact htU,
        lt_of_le_of_ne htU ht_ne_U, fun _ => lt_of_le_of_ne htL ht_ne_L.symm⟩
  choose r hr using hex
  exact ⟨r, fun k => (hr k).1, fun k => (hr k).2⟩

lemma reducedQ_eq_prod {n : ℕ} (hn : 0 < n) (α β : Fin n → ℝ) (x : ℝ)
    (r : Fin (distinctBeta β).card → ℝ)
    (hr0 : ∀ k, reducedQ α β x (r k) = 0)
    (hr_inj : Function.Injective r) :
    ∀ t : ℝ, reducedQ α β x t = (n : ℝ) * ∏ k, (r k - t) := by
  let m := (distinctBeta β).card
  let b := sortedBeta β
  let A := weightBeta α β
  let Qp : ℝ[X] :=
    C (n : ℝ) * ∏ k : Fin m, (C (b k) - X) -
      C (1 / x) * ∑ k : Fin m, C (A k) * ∏ l ∈ univ.erase k, (C (b l) - X)
  let Rp : ℝ[X] := C (n : ℝ) * ∏ k : Fin m, (C (r k) - X)
  have hQeval : ∀ t : ℝ, Qp.eval t = reducedQ α β x t := by
    intro t
    simp only [Qp, reducedQ, eval_sub, eval_mul, eval_C, Polynomial.eval_prod,
      Polynomial.eval_finsetSum, eval_X, b, A]
    rfl
  have hReval : ∀ t : ℝ, Rp.eval t = (n : ℝ) * ∏ k, (r k - t) := by
    intro t
    simp only [Rp, eval_mul, eval_C, Polynomial.eval_prod, eval_sub, eval_X]
    rfl
  -- Compare leading terms: both Qp and Rp have degree m and leading coeff n * (-1)^m
  have hlin : ∀ (s : Finset (Fin m)) (c : Fin m → ℝ),
      (∏ k ∈ s, (C (c k) - X)).degree = (s.card : WithBot ℕ) ∧
      (∏ k ∈ s, (C (c k) - X)).leadingCoeff = (-1 : ℝ) ^ s.card := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hd1 : (C (c a) - X : ℝ[X]).degree = (1 : ℕ) := by
        rw [sub_eq_add_neg, add_comm]
        have : (-X : ℝ[X]).degree = 1 := by simp
        rw [degree_add_eq_left_of_degree_lt]
        · exact this
        · rw [this]; exact lt_of_le_of_lt degree_C_le (by decide)
      have hl1 : (C (c a) - X : ℝ[X]).leadingCoeff = -1 := by
        rw [Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some hd1]
        simp
      have hdm := degree_mul (p := C (c a) - X) (q := ∏ k ∈ s, (C (c k) - X))
      rw [hd1, ih.1] at hdm
      refine ⟨by rw [hdm]; norm_cast; ring, ?_⟩
      rw [leadingCoeff_mul, hl1, ih.2, pow_succ']
  have hT1_deg : (C (n : ℝ) * ∏ k : Fin m, (C (b k) - X)).degree = (m : WithBot ℕ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [degree_C_mul hn0, (hlin univ b).1]
    simp
  have hT1_lc : (C (n : ℝ) * ∏ k : Fin m, (C (b k) - X)).leadingCoeff = (n : ℝ) * (-1 : ℝ) ^ m := by
    rw [leadingCoeff_mul, leadingCoeff_C, (hlin univ b).2]
    simp
  have hT2_deg : (C (1 / x) * ∑ k : Fin m, C (A k) * ∏ l ∈ univ.erase k, (C (b l) - X)).degree < (m : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have hC : (C (1 / x) : ℝ[X]).degree ≤ 0 := degree_C_le
    have hS : (∑ k : Fin m, C (A k) * ∏ l ∈ univ.erase k, (C (b l) - X)).degree ≤
        ((m - 1 : ℕ) : WithBot ℕ) := by
      refine le_trans (degree_sum_le _ _) (Finset.sup_le ?_)
      intro k _
      refine le_trans (degree_mul_le _ _) ?_
      have hCa : (C (A k) : ℝ[X]).degree ≤ 0 := degree_C_le
      have hp := (hlin (univ.erase k) b).1
      rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin] at hp
      calc (C (A k)).degree + (∏ l ∈ univ.erase k, (C (b l) - X)).degree
          ≤ 0 + ((m - 1 : ℕ) : WithBot ℕ) := add_le_add hCa hp.le
        _ = ((m - 1 : ℕ) : WithBot ℕ) := zero_add _
    have hmpos : 0 < m := card_distinctBeta_pos hn β
    calc (C (1 / x)).degree + (∑ k : Fin m, C (A k) * ∏ l ∈ univ.erase k, (C (b l) - X)).degree
        ≤ 0 + ((m - 1 : ℕ) : WithBot ℕ) := add_le_add hC hS
      _ = ((m - 1 : ℕ) : WithBot ℕ) := zero_add _
      _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.sub_lt hmpos zero_lt_one)
  have hQp_deg : Qp.degree = (m : WithBot ℕ) := by
    dsimp only [Qp]
    rw [degree_sub_eq_left_of_degree_lt (by rw [hT1_deg]; exact hT2_deg), hT1_deg]
  have hQp_lc : Qp.leadingCoeff = (n : ℝ) * (-1 : ℝ) ^ m := by
    dsimp only [Qp]
    rw [leadingCoeff_sub_of_degree_lt (by rw [hT1_deg]; exact hT2_deg), hT1_lc]
  have hRp_deg : Rp.degree = (m : WithBot ℕ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [Rp]
    rw [degree_C_mul hn0, (hlin univ r).1]
    simp
  have hRp_lc : Rp.leadingCoeff = (n : ℝ) * (-1 : ℝ) ^ m := by
    dsimp only [Rp]
    rw [leadingCoeff_mul, leadingCoeff_C, (hlin univ r).2]
    simp
  have hD_deg : (Qp - Rp).degree < (m : WithBot ℕ) := by
    have hcoeff : (Qp - Rp).coeff m = 0 := by
      rw [coeff_sub]
      have h1 : Qp.coeff m = Qp.leadingCoeff := by
        rw [Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some hQp_deg]
      have h2 : Rp.coeff m = Rp.leadingCoeff := by
        rw [Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some hRp_deg]
      rw [h1, h2, hQp_lc, hRp_lc, sub_self]
    have hle : (Qp - Rp).degree ≤ (m : WithBot ℕ) :=
      le_trans (degree_sub_le Qp Rp) (max_le hQp_deg.le hRp_deg.le)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hne : (Qp - Rp) ≠ 0 := fun h0 => by
      rw [h0, degree_zero] at heq
      exact WithBot.bot_ne_coe heq
    have hlc_ne : (Qp - Rp).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some heq] at hlc_ne
    exact hlc_ne hcoeff
  have hD_zero : Qp - Rp = 0 := by
    by_contra hne
    have hsub : univ.image r ⊆ (Qp - Rp).roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hne]
      rw [IsRoot, eval_sub, hQeval, hReval, hr0 k,
        Finset.prod_eq_zero (mem_univ k) (sub_self _), mul_zero, sub_self]
    have hcard1 : (univ.image r).card = m := by
      rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Qp - Rp).roots.toFinset.card ≤ (Qp - Rp).roots.card :=
      Multiset.toFinset_card_le _
    have hcard3 : (Qp - Rp).roots.card ≤ (Qp - Rp).natDegree := Polynomial.card_roots' _
    have hnat : (Qp - Rp).natDegree < m := by
      rw [degree_eq_natDegree hne] at hD_deg
      exact WithBot.coe_lt_coe.mp hD_deg
    have hcard_le := Finset.card_le_card hsub
    omega
  intro t
  have hQR : Qp = Rp := sub_eq_zero.mp hD_zero
  rw [← hQeval, hQR, hReval]

lemma bisect_spec (f : ℝ → ℝ) (r L U : ℝ)
    (hsign : ∀ t ∈ Set.Icc L U, (0 ≤ f t ↔ t ≤ r))
    (N : ℕ) (a b : ℝ) (ha : L ≤ a) (hb : b ≤ U) (har : a ≤ r) (hrb : r ≤ b) :
    let iv := bisect f N a b
    iv.1 ≤ r ∧ r ≤ iv.2 ∧ iv.2 - iv.1 = (b - a) / 2 ^ N := by
  induction N generalizing a b with
  | zero =>
    dsimp only [bisect]
    rw [pow_zero, div_one]
    exact ⟨har, hrb, rfl⟩
  | succ N ih =>
    dsimp only [bisect]
    let mid := (a + b) / 2
    have hmidL : L ≤ mid := by dsimp only [mid]; linarith
    have hmidU : mid ≤ U := by dsimp only [mid]; linarith
    split_ifs with hfm
    · have hmidr : mid ≤ r := (hsign mid ⟨hmidL, hmidU⟩).mp hfm
      have hres := ih mid b hmidL hb hmidr hrb
      refine ⟨hres.1, hres.2.1, ?_⟩
      rw [hres.2.2]
      dsimp only [mid]
      ring
    · have hrmid : r ≤ mid := le_of_lt (not_le.mp ((hsign mid ⟨hmidL, hmidU⟩).not.mp hfm))
      have hres := ih a mid ha hmidU har hrmid
      refine ⟨hres.1, hres.2.1, ?_⟩
      rw [hres.2.2]
      dsimp only [mid]
      ring

lemma part1_full :
    ∀ (n : ℕ), 0 < n → ∀ (α β : Fin n → ℝ) (x : ℝ),
      (∀ i, 0 < α i) → (∀ i, 0 < β i) → 0 < x →
      (∀ t : ℝ, (∀ i, t ≠ β i) →
        (polyP α β x t = 0 ↔ ∑ i, α i / (β i - t) = (n : ℝ) * x)) ∧
      ∃ r : Fin (distinctBeta β).card → ℝ,
        (∀ t : ℝ, polyP α β x t =
          (n : ℝ) * (∏ k, (sortedBeta β k - t) ^ (multBeta β k - 1)) *
            ∏ k, (r k - t)) ∧
        (∀ k : Fin (distinctBeta β).card,
          bracketL α β x k ≤ r k ∧ r k ≤ bracketU α β x k ∧ r k < sortedBeta β k ∧
          (∀ h : 0 < k.val, sortedBeta β ⟨k.val - 1, by omega⟩ < r k)) ∧
        (∀ k : Fin (distinctBeta β).card, ∀ N : ℕ,
          let iv := rootBisect α β x k N
          iv.1 ≤ r k ∧ r k ≤ iv.2 ∧
          iv.2 - iv.1 = (bracketU α β x k - bracketL α β x k) / 2 ^ N) := by
  intro n hn α β x hα _hβ hx
  refine ⟨fun t ht => secular_iff α β x t hx ht, ?_⟩
  obtain ⟨r, hr0, hr_loc⟩ := exists_roots_reducedQ hn α β x hα hx
  have hr_strict : StrictMono r := by
    intro k₁ k₂ hlt
    have hk₂_pos : 0 < k₂.val := lt_of_le_of_lt (Nat.zero_le _) hlt
    have h1 : r k₁ < sortedBeta β k₁ := (hr_loc k₁).2.2.1
    have h2 : sortedBeta β k₁ ≤ sortedBeta β ⟨k₂.val - 1, by omega⟩ :=
      (sortedBeta β).monotone (by simp [Fin.le_def]; omega)
    have h3 : sortedBeta β ⟨k₂.val - 1, by omega⟩ < r k₂ := (hr_loc k₂).2.2.2 hk₂_pos
    linarith
  have hQprod := reducedQ_eq_prod hn α β x r hr0 hr_strict.injective
  refine ⟨r, ?_, hr_loc, ?_⟩
  · intro t
    rw [polyP_eq_mul_reducedQ α β x t, hQprod t]
    ring
  · intro k N
    apply bisect_spec (fun t => (-1 : ℝ) ^ k.val * reducedQ α β x t) (r k)
      (bracketL α β x k) (bracketU α β x k)
    · intro t ⟨htL, htU⟩
      rw [hQprod t]
      -- Split univ into {l | l < k}, {k}, {l | k < l}
      let L := univ.filter (fun l : Fin (distinctBeta β).card => l < k)
      let R := univ.filter (fun l : Fin (distinctBeta β).card => k < l)
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro l hl hr
        exact lt_asymm (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
      have hunion : univ.erase k = L ∪ R := by
        ext l
        simp only [Finset.mem_erase, mem_univ, and_true, Finset.mem_union, L, R,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      have hcardL : L.card = k.val := by
        have heq : L = Finset.Iio k := by ext l; simp [L]
        rw [heq, Fin.card_Iio]
      have hprod_split : ∏ l, (r l - t) =
          (r k - t) * ((-1 : ℝ) ^ k.val * (∏ l ∈ L, (t - r l)) * ∏ l ∈ R, (r l - t)) := by
        rw [← Finset.mul_prod_erase univ (fun l => r l - t) (mem_univ k),
          hunion, Finset.prod_union hdisj]
        have hL : ∏ l ∈ L, (r l - t) = (-1 : ℝ) ^ k.val * ∏ l ∈ L, (t - r l) := by
          have hneg : ∀ l ∈ L, r l - t = (-1 : ℝ) * (t - r l) := fun l _ => by ring
          rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, hcardL]
        rw [hL]
      have hsq : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by
        rw [← mul_pow]; norm_num
      have hrew : (-1 : ℝ) ^ k.val * ((n : ℝ) * ∏ l, (r l - t)) =
          ((n : ℝ) * (∏ l ∈ L, (t - r l)) * (∏ l ∈ R, (r l - t))) * (r k - t) := by
        rw [hprod_split]
        calc (-1 : ℝ) ^ k.val * ((n : ℝ) * ((r k - t) *
              ((-1 : ℝ) ^ k.val * (∏ l ∈ L, (t - r l)) * ∏ l ∈ R, (r l - t))))
            = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
                (((n : ℝ) * (∏ l ∈ L, (t - r l)) * (∏ l ∈ R, (r l - t))) * (r k - t)) := by ring
          _ = _ := by rw [hsq, one_mul]
      rw [hrew]
      have hLpos : 0 < ∏ l ∈ L, (t - r l) := by
        apply Finset.prod_pos
        intro l hl
        have hlk : l < k := (Finset.mem_filter.mp hl).2
        have hkpos : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hlk
        have hbrL : bracketL α β x k = sortedBeta β ⟨k.val - 1, by omega⟩ := by
          simp [bracketL, hkpos.ne']
        have h1 : r l < sortedBeta β l := (hr_loc l).2.2.1
        have h2 : sortedBeta β l ≤ sortedBeta β ⟨k.val - 1, by omega⟩ :=
          (sortedBeta β).monotone (by simp [Fin.le_def]; omega)
        linarith
      have hRpos : 0 < ∏ l ∈ R, (r l - t) := by
        apply Finset.prod_pos
        intro l hl
        have hkl : k < l := (Finset.mem_filter.mp hl).2
        have hlpos : 0 < l.val := lt_of_le_of_lt (Nat.zero_le _) hkl
        have hbrU : bracketU α β x k ≤ sortedBeta β k := by
          by_cases hk0 : k.val = 0
          · simp only [bracketU, hk0, ↓reduceIte]
            have hAk := weightBeta_pos α β hα k
            have hnx : 0 < (n : ℝ) * x := by positivity
            linarith [div_pos hAk hnx]
          · simp [bracketU, hk0]
        have h1 : sortedBeta β k ≤ sortedBeta β ⟨l.val - 1, by omega⟩ :=
          (sortedBeta β).monotone (by simp [Fin.le_def]; omega)
        have h2 : sortedBeta β ⟨l.val - 1, by omega⟩ < r l := (hr_loc l).2.2.2 hlpos
        linarith
      have hCpos : 0 < (n : ℝ) * (∏ l ∈ L, (t - r l)) * (∏ l ∈ R, (r l - t)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        positivity
      rw [mul_nonneg_iff_of_pos_left hCpos, sub_nonneg]
    · exact le_rfl
    · exact le_rfl
    · exact (hr_loc k).1
    · exact (hr_loc k).2.1

/-!
Part 2: Non-solvable totally real quintic (Abel-Ruffini obstruction for `n ≥ 5`).
-/

noncomputable def fZ : ℤ[X] :=
  X ^ 5 - C 10 * X ^ 4 + C 25 * X ^ 3 + C 30 * X ^ 2 - C 176 * X + C 154

noncomputable def fQ : ℚ[X] := fZ.map (Int.castRingHom ℚ)

lemma fZ_monic : fZ.Monic := by
  unfold fZ; monicity!

lemma fZ_natDegree : fZ.natDegree = 5 := by
  unfold fZ; compute_degree!

lemma fQ_monic : fQ.Monic := fZ_monic.map _

lemma fQ_natDegree : fQ.natDegree = 5 := by
  rw [fQ, fZ_monic.natDegree_map, fZ_natDegree]

lemma fZ_mod5 : fZ.map (Int.castRingHom (ZMod 5)) = X ^ 5 - X - 1 := by
  unfold fZ
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  have h10 : Int.castRingHom (ZMod 5) 10 = 0 := by decide
  have h25 : Int.castRingHom (ZMod 5) 25 = 0 := by decide
  have h30 : Int.castRingHom (ZMod 5) 30 = 0 := by decide
  have h176 : Int.castRingHom (ZMod 5) 176 = 1 := by decide
  have h154 : Int.castRingHom (ZMod 5) 154 = -1 := by decide
  rw [h10, h25, h30, h176, h154]
  simp only [map_zero, map_one, map_neg]
  ring

lemma zmod5_no_root (x : ZMod 5) : x ^ 5 - x - 1 ≠ 0 := by
  revert x; decide

lemma zmod5_ab_check (a b : ZMod 5) :
    ¬ (a * (2 * a * b - a ^ 3) + b * (a ^ 2 - b) = -1 ∧ b * (2 * a * b - a ^ 3) = -1) := by
  revert a b; decide

lemma zmod5_no_quad_factor (a b c d e : ZMod 5) :
    (X ^ 5 - X - 1 : (ZMod 5)[X]) ≠
      (X ^ 2 + C a * X + C b) * (X ^ 3 + C c * X ^ 2 + C d * X + C e) := by
  intro h
  have h4 := congr_arg (fun p => p.coeff 4) h
  have h3 := congr_arg (fun p => p.coeff 3) h
  have h2 := congr_arg (fun p => p.coeff 2) h
  have h1 := congr_arg (fun p => p.coeff 1) h
  have h0 := congr_arg (fun p => p.coeff 0) h
  simp only [coeff_add, coeff_sub, coeff_mul, coeff_X_pow, coeff_X, coeff_one,
    coeff_C, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at h4 h3 h2 h1 h0
  norm_num at h4 h3 h2 h1 h0
  have hc : c = -a := by
    have : c + a = 0 := by linear_combination -h4
    linear_combination this
  have hd : d = a ^ 2 - b := by
    have : d + a * c + b = 0 := by linear_combination -h3
    rw [hc] at this
    linear_combination this
  have he : e = 2 * a * b - a ^ 3 := by
    have : e + a * d + b * c = 0 := by linear_combination -h2
    rw [hc, hd] at this
    linear_combination this
  apply zmod5_ab_check a b
  rw [hd, he] at h1
  rw [he] at h0
  constructor
  · linear_combination -h1
  · linear_combination -h0

lemma irred_mod5 : Irreducible (X ^ 5 - X - 1 : (ZMod 5)[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmon : (X ^ 5 - X - 1 : (ZMod 5)[X]).Monic := by monicity!
  have hdeg : (X ^ 5 - X - 1 : (ZMod 5)[X]).natDegree = 5 := by compute_degree!
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have hp0 : p ≠ 0 := fun h => by simp [h] at hpq; exact hmon.ne_zero hpq
    have hq0 : q ≠ 0 := fun h => by simp [h] at hpq; exact hmon.ne_zero hpq
    have hd : p.natDegree + q.natDegree = 5 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_contra hnu
    push Not at hnu
    have hp1 : 1 ≤ p.natDegree := by
      by_contra h; push Not at h
      have hp0' : p.natDegree = 0 := by omega
      exact hnu.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp0, hp0']; rfl))
    have hq1 : 1 ≤ q.natDegree := by
      by_contra h; push Not at h
      have hq0' : q.natDegree = 0 := by omega
      exact hnu.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hq0']; rfl))
    let p' := C p.leadingCoeff⁻¹ * p
    let q' := C q.leadingCoeff⁻¹ * q
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
    have hpq' : X ^ 5 - X - 1 = p' * q' := by
      dsimp [p', q']
      rw [mul_mul_mul_comm, ← C_mul, ← mul_inv, hlc, inv_one, C_1, one_mul, hpq]
    have hp'm : p'.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0)]
    have hq'm : q'.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0)]
    have hp'd : p'.natDegree = p.natDegree :=
      natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0))
    have hq'd : q'.natDegree = q.natDegree :=
      natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0))
    have hno1 : ∀ u v : (ZMod 5)[X], X ^ 5 - X - 1 = u * v → u.Monic → u.natDegree = 1 → False := by
      intro u v huv hum hud
      have heq : u = X + C (u.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp [show u.coeff 1 = 1 by rw [← hud]; exact hum.coeff_natDegree]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2), coeff_X]
      have hroot : eval (-u.coeff 0) (X ^ 5 - X - 1 : (ZMod 5)[X]) = 0 := by
        rw [huv, eval_mul, heq]; simp
      simp only [eval_sub, eval_pow, eval_X, eval_one] at hroot
      exact zmod5_no_root (-u.coeff 0) hroot
    have hno2 : ∀ u v : (ZMod 5)[X], X ^ 5 - X - 1 = u * v → u.Monic → v.Monic →
        u.natDegree = 2 → v.natDegree = 3 → False := by
      intro u v huv hum hvm hud hvd
      have hu : u = X ^ 2 + C (u.coeff 1) * X + C (u.coeff 0) := by
        ext k
        rcases k with _ | _ | _ | k
        · simp
        · simp
        · simp [show u.coeff 2 = 1 by rw [← hud]; exact hum.coeff_natDegree]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 3)]
      have hv : v = X ^ 3 + C (v.coeff 2) * X ^ 2 + C (v.coeff 1) * X + C (v.coeff 0) := by
        ext k
        rcases k with _ | _ | _ | _ | k
        · simp
        · simp
        · simp
        · simp [show v.coeff 3 = 1 by rw [← hvd]; exact hvm.coeff_natDegree]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < k + 4)]
      rw [hu, hv] at huv
      exact zmod5_no_quad_factor _ _ _ _ _ huv
    have hcase : p'.natDegree = 1 ∨ p'.natDegree = 2 ∨ q'.natDegree = 1 ∨ q'.natDegree = 2 := by omega
    rcases hcase with h | h | h | h
    · exact hno1 p' q' hpq' hp'm h
    · exact hno2 p' q' hpq' hp'm hq'm h (by omega)
    · exact hno1 q' p' (by rw [mul_comm]; exact hpq') hq'm h
    · exact hno2 q' p' (by rw [mul_comm]; exact hpq') hq'm hp'm h (by omega)

lemma irred_fZ : Irreducible fZ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hred : Irreducible (fZ.map (Int.castRingHom (ZMod 5))) := by
    rw [fZ_mod5]; exact irred_mod5
  refine ⟨fun hu => hred.not_isUnit (hu.map (mapRingHom _)), fun p q hpq => ?_⟩
  have hmap : fZ.map (Int.castRingHom (ZMod 5)) =
      p.map (Int.castRingHom (ZMod 5)) * q.map (Int.castRingHom (ZMod 5)) := by
    rw [hpq, Polynomial.map_mul]
  have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hpq, fZ_monic.leadingCoeff]
  have hpu : IsUnit p.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
  have hqu : IsUnit q.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlc
  have hp_deg : (p.map (Int.castRingHom (ZMod 5))).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ hpu
  have hq_deg : (q.map (Int.castRingHom (ZMod 5))).natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ hqu
  rcases hred.isUnit_or_isUnit hmap with h1 | h2
  · left
    have hd0 : p.natDegree = 0 := by rw [← hp_deg]; exact natDegree_eq_zero_of_isUnit h1
    rw [eq_C_of_natDegree_eq_zero hd0]
    exact isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hpu)
  · right
    have hd0 : q.natDegree = 0 := by rw [← hq_deg]; exact natDegree_eq_zero_of_isUnit h2
    rw [eq_C_of_natDegree_eq_zero hd0]
    exact isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hqu)

lemma irred_fQ : Irreducible fQ := by
  rw [fQ, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_monic.isPrimitive]
  exact irred_fZ

lemma fZ_mod3 : fZ.map (Int.castRingHom (ZMod 3)) =
    (X + 1) * (X - 1) * (X ^ 3 - X ^ 2 - X - 1) := by
  unfold fZ
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  have h10 : Int.castRingHom (ZMod 3) 10 = 1 := by decide
  have h25 : Int.castRingHom (ZMod 3) 25 = 1 := by decide
  have h30 : Int.castRingHom (ZMod 3) 30 = 0 := by decide
  have h176 : Int.castRingHom (ZMod 3) 176 = -1 := by decide
  have h154 : Int.castRingHom (ZMod 3) 154 = 1 := by decide
  rw [h10, h25, h30, h176, h154]
  simp only [map_zero, map_one, map_neg]
  have h2 : (2 : (ZMod 3)[X]) = -1 := by
    rw [← map_ofNat C 2, ← C_1, ← C_neg]
    congr 1
  ring_nf
  rw [h2]
  ring

lemma g3_irred : Irreducible (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]) := by
  have hno : ∀ x : ZMod 3, eval x (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]) ≠ 0 := by
    intro x; simp only [eval_sub, eval_pow, eval_X, eval_one]; revert x; decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmon : (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]).Monic := by monicity!
  have hdeg : (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have hp0 : p ≠ 0 := fun h => by simp [h] at hpq; exact hmon.ne_zero hpq
    have hq0 : q ≠ 0 := fun h => by simp [h] at hpq; exact hmon.ne_zero hpq
    have hd : p.natDegree + q.natDegree = 3 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_contra hnu; push Not at hnu
    have hp1 : 1 ≤ p.natDegree := by
      by_contra h; push Not at h
      have hp0' : p.natDegree = 0 := by omega
      exact hnu.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp0, hp0']; rfl))
    have hq1 : 1 ≤ q.natDegree := by
      by_contra h; push Not at h
      have hq0' : q.natDegree = 0 := by omega
      exact hnu.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hq0']; rfl))
    have hdeg1 : ∀ u v : (ZMod 3)[X], X ^ 3 - X ^ 2 - X - 1 = u * v → u.natDegree = 1 → False := by
      intro u v huv hud
      have hu0 : u ≠ 0 := fun h => by simp [h] at hud
      have hr : eval (-u.coeff 0 / u.coeff 1) u = 0 := by
        have heq : u = C (u.coeff 1) * X + C (u.coeff 0) := by
          ext k; rcases k with _ | _ | k
          · simp
          · simp
          · simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
        have hc1 : u.coeff 1 ≠ 0 := by
          rw [← hud]; exact leadingCoeff_ne_zero.mpr hu0
        rw [heq]; simp [mul_div_cancel₀ _ hc1]
      exact hno _ (by rw [huv, eval_mul, hr, zero_mul])
    rcases (show p.natDegree = 1 ∨ q.natDegree = 1 by omega) with h | h
    · exact hdeg1 p q hpq h
    · exact hdeg1 q p (by rw [mul_comm]; exact hpq) h

lemma three_dvd_card_gal : 3 ∣ Nat.card fQ.Gal := by
  let L := fQ.SplittingField
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : fQ.IsSplittingField ℚ L := Polynomial.IsSplittingField.splittingField fQ
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field irred_fQ.separable
  let O := NumberField.RingOfIntegers L
  let p : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp_prime : p.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)]
    exact Int.prime_three
  have : p.IsMaximal := Ideal.IsPrime.isMaximal hp_prime (by simp [p])
  have : Module.Finite ℤ O := IsIntegralClosure.finite ℤ ℚ L O
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ O := inferInstance
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := (inferInstance : Nonempty (p.primesOver O))
  have : P.IsPrime := hP_prime
  have : P.LiesOver p := hP_over
  have : P.IsMaximal := hP_prime.isMaximal (by
    intro hbot
    have h3 : (3 : ℤ) ∈ p := Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.LiesOver.over (p := p) (P := P), hbot] at h3
    simp [Ideal.under] at h3)
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p O (L ≃ₐ[ℚ] L)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg p P (L ≃ₐ[ℚ] L)] at hfund
  have hdvd_gal : P.inertiaDeg ℤ ∣ Nat.card fQ.Gal := by
    refine ⟨(p.primesOver O).ncard * p.ramificationIdxIn O, ?_⟩
    change Nat.card (L ≃ₐ[ℚ] L) = _
    rw [← hfund]
    ring
  have hsplitsL : (fQ.map (algebraMap ℚ L)).Splits := SplittingField.splits fQ
  have hm_fZ : fZ.map (algebraMap ℤ L) = fQ.map (algebraMap ℚ L) := by
    change fZ.map (algebraMap ℤ L) = (fZ.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)
    rw [Polynomial.map_map]
    congr 1
  have hint : ∀ r ∈ (fQ.map (algebraMap ℚ L)).roots, r ∈ integralClosure ℤ L := by
    intro r hr
    refine ⟨fZ, fZ_monic, ?_⟩
    have h0 : Polynomial.eval r (fQ.map (algebraMap ℚ L)) = 0 :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero fQ_monic.ne_zero)).mp hr
    rw [Polynomial.eval₂_eq_eval_map, hm_fZ, h0]
  classical
  let liftO : L → O := fun r => if h : r ∈ integralClosure ℤ L then ⟨r, h⟩ else 0
  let rootsO : Multiset O := (fQ.map (algebraMap ℚ L)).roots.map liftO
  have hprodL : fZ.map (algebraMap ℤ L) = (rootsO.map (fun a : O => X - C (a : L))).prod := by
    rw [hm_fZ]
    have hsp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (fQ_monic.map (algebraMap ℚ L)) (hsplitsL.natDegree_eq_card_roots).symm
    rw [← hsp]
    congr 1
    dsimp only [rootsO]
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro r hr
    have hlift : liftO r = (⟨r, hint r hr⟩ : O) := dif_pos (hint r hr)
    exact congr_arg (fun y : L => X - C y) (congr_arg (Subtype.val : O → L) hlift).symm
  have hprodO : fZ.map (algebraMap ℤ O) = (rootsO.map (fun a : O => X - C a)).prod := by
    apply Polynomial.map_injective (algebraMap O L) (Subtype.val_injective)
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    have hcomp : (algebraMap O L).comp (algebraMap ℤ O) = algebraMap ℤ L := rfl
    rw [hcomp, hprodL]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  have hinertia : P.inertiaDeg ℤ = Module.finrank (ℤ ⧸ p) (O ⧸ P) :=
    Ideal.inertiaDeg_eq_of_isFractionRing p P (ℤ ⧸ p) (O ⧸ P)
  let e3 : ℤ ⧸ p ≃+* ZMod 3 := Int.quotientSpanNatEquivZMod 3
  let φ : ZMod 3 →+* O ⧸ P := (algebraMap (ℤ ⧸ p) (O ⧸ P)).comp e3.symm.toRingHom
  have hφ_comp : φ.comp (Int.castRingHom (ZMod 3)) = (Ideal.Quotient.mk P).comp (algebraMap ℤ O) := by
    ext x
    change algebraMap (ℤ ⧸ p) (O ⧸ P) (e3.symm (Int.castRingHom (ZMod 3) x)) = Ideal.Quotient.mk P (algebraMap ℤ O x)
    have h1 := RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_castRingHom 3) x
    simp only [RingHom.comp_apply] at h1
    change algebraMap (ℤ ⧸ p) (O ⧸ P) (((Int.quotientSpanNatEquivZMod 3).symm : ZMod 3 →+* ℤ ⧸ p) (Int.castRingHom (ZMod 3) x)) = _
    rw [h1]
    rfl
  have hprodK : (fZ.map (Int.castRingHom (ZMod 3))).map φ =
      (rootsO.map (fun a => X - C (Ideal.Quotient.mk P a))).prod := by
    rw [Polynomial.map_map, hφ_comp, ← Polynomial.map_map, hprodO,
      Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro a _; simp
  let g3' : (ℤ ⧸ p)[X] := (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]).map e3.symm.toRingHom
  have hg3'_irred : Irreducible g3' :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e3.symm).toMulEquiv).mpr g3_irred
  have hg3'_monic : g3'.Monic := (by monicity! : (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]).Monic).map _
  have hg3'_deg : g3'.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective e3.symm.injective]; compute_degree!
  have hg3'_map : g3'.map (algebraMap (ℤ ⧸ p) (O ⧸ P)) =
      (X ^ 3 - X ^ 2 - X - 1 : (ZMod 3)[X]).map φ := by
    simp [g3', φ]
  have hg3_dvd : g3'.map (algebraMap (ℤ ⧸ p) (O ⧸ P)) ∣
      (rootsO.map (fun a => X - C (Ideal.Quotient.mk P a))).prod := by
    rw [hg3'_map, ← hprodK, fZ_mod3, Polynomial.map_mul]
    exact dvd_mul_left _ _
  have hg3_ne : g3'.map (algebraMap (ℤ ⧸ p) (O ⧸ P)) ≠ 0 :=
    Polynomial.map_ne_zero hg3'_irred.ne_zero
  have hhas_root : ∃ α : O ⧸ P, Polynomial.aeval α g3' = 0 := by
    have hsp_prod : ((rootsO.map (fun a => X - C (Ideal.Quotient.mk P a))).prod).Splits := by
      apply Polynomial.Splits.multisetProd
      intro q hq
      rcases Multiset.mem_map.mp hq with ⟨a, _, rfl⟩
      exact Polynomial.Splits.X_sub_C _
    have hprod_ne : (rootsO.map (fun a => X - C (Ideal.Quotient.mk P a))).prod ≠ 0 := by
      rw [← hprodK]
      apply Polynomial.map_ne_zero
      rw [fZ_mod3]
      exact mul_ne_zero (mul_ne_zero (by intro h; have := congr_arg (eval 0) h; simp at this)
        (by intro h; have := congr_arg (eval 0) h; simp at this)) g3_irred.ne_zero
    have hsp_g3 : (g3'.map (algebraMap (ℤ ⧸ p) (O ⧸ P))).Splits :=
      Polynomial.Splits.of_dvd hsp_prod hprod_ne hg3_dvd
    have hdeg_g3 : (g3'.map (algebraMap (ℤ ⧸ p) (O ⧸ P))).natDegree = 3 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ℤ ⧸ p) (O ⧸ P)).injective, hg3'_deg]
    obtain ⟨α, hα⟩ := Polynomial.Splits.exists_eval_eq_zero hsp_g3
      (by rw [Polynomial.degree_eq_natDegree hg3_ne, hdeg_g3]; decide)
    exact ⟨α, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hα⟩
  obtain ⟨α, hα⟩ := hhas_root
  have hmin : minpoly (ℤ ⧸ p) α = g3' :=
    (minpoly.eq_of_irreducible_of_monic hg3'_irred hα hg3'_monic).symm
  have hdvd3 : 3 ∣ Module.finrank (ℤ ⧸ p) (O ⧸ P) := by
    let E := IntermediateField.adjoin (ℤ ⧸ p) ({α} : Set (O ⧸ P))
    have hE : Module.finrank (ℤ ⧸ p) E = 3 := by
      rw [IntermediateField.adjoin.finrank ⟨g3', hg3'_monic, hα⟩, hmin, hg3'_deg]
    have hmul := Module.finrank_mul_finrank (ℤ ⧸ p) E (O ⧸ P)
    rw [hE] at hmul
    exact ⟨Module.finrank E (O ⧸ P), hmul.symm⟩
  rw [← hinertia] at hdvd3
  exact dvd_trans hdvd3 hdvd_gal

lemma not_solvable_of_dvd_15 (H : Subgroup (Equiv.Perm (Fin 5)))
    (h3 : 3 ∣ Nat.card H) (h5 : 5 ∣ Nat.card H) : ¬ Group.IsSolvable H := by
  have h15 : 15 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5
  let A := alternatingGroup (Fin 5)
  let K : Subgroup A := H.subgroupOf A
  let sgnH : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
  have hK_ker : Nat.card K = Nat.card sgnH.ker := by
    let e : K ≃ sgnH.ker :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, by
          change Equiv.Perm.sign x.1.1 = 1
          exact x.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hmul_H : Nat.card sgnH.ker * Nat.card sgnH.range = Nat.card H := by
    have h2 : sgnH.ker.index = Nat.card sgnH.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sgnH).toEquiv
    rw [← h2]
    exact Subgroup.card_mul_index sgnH.ker
  have hrng_dvd2 : Nat.card sgnH.range ∣ 2 := by
    have h1 : Nat.card sgnH.range ∣ Nat.card ℤˣ := Subgroup.card_subgroup_dvd_card sgnH.range
    have h2 : Nat.card ℤˣ = 2 := by simp
    rwa [h2] at h1
  have h15K : 15 ∣ Nat.card K := by
    rw [hK_ker]
    have h15' : 15 ∣ Nat.card sgnH.ker * Nat.card sgnH.range := by
      rw [hmul_H]; exact h15
    exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.coprime_dvd_right hrng_dvd2 (by decide)) h15'
  have hA_card : Nat.card A = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hK_mul : K.index * Nat.card K = 60 := by
    rw [Subgroup.index_mul_card, hA_card]
  have hK_idx_le : K.index ≤ 4 := by
    obtain ⟨m, hm⟩ := h15K
    have hmpos : 0 < m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      rw [hm, mul_zero] at hK_mul
      omega
    nlinarith
  have hSimple : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have hK_top : K = ⊤ := by
    by_contra hne
    let ψ : A →* Equiv.Perm (A ⧸ K) := MulAction.toPermHom A (A ⧸ K)
    have hker_ne : ψ.ker ≠ ⊤ := by
      intro htop
      apply hne
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ ψ.ker := by rw [htop]; trivial
      have hact : g • ((1 : A) : A ⧸ K) = ((1 : A) : A ⧸ K) := by
        simpa [MonoidHom.mem_ker, ψ, Equiv.ext_iff] using congr_arg (fun e => e ((1 : A) : A ⧸ K)) hg
      change ((g * 1 : A) : A ⧸ K) = ((1 : A) : A ⧸ K) at hact
      rw [mul_one, QuotientGroup.eq] at hact
      simpa using inv_mem_iff.mp hact
    have hker_bot : ψ.ker = ⊥ :=
      (hSimple.eq_bot_or_eq_top_of_normal _ ψ.normal_ker).resolve_right hker_ne
    have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
    have hle : Nat.card A ≤ Nat.card (Equiv.Perm (A ⧸ K)) := Nat.card_le_card_of_injective ψ hinj
    rw [hA_card, Nat.card_perm] at hle
    change 60 ≤ (K.index).factorial at hle
    have : (K.index).factorial ≤ 24 := by
      interval_cases K.index <;> decide
    omega
  have hAleH : A ≤ H := by
    intro g hg
    have : (⟨g, hg⟩ : A) ∈ K := by rw [hK_top]; trivial
    exact this
  intro hH
  have hA_solv : Group.IsSolvable A :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hAleH)
      (Subgroup.inclusion_injective hAleH)
  have hA_nontriv : Nontrivial A := by
    have : 1 < Nat.card A := by rw [hA_card]; omega
    exact Finite.one_lt_card_iff_nontrivial.mp this
  have hA_not_ab : ¬ IsMulCommutative A := by
    intro hab
    let p1 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    let p2 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3
    have hp1 : p1 ∈ A := by
      change Equiv.Perm.sign p1 = 1
      simp [p1, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    have hp2 : p2 ∈ A := by
      change Equiv.Perm.sign p2 = 1
      simp [p2, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3)]
    have hcomm := congr_arg Subtype.val (hab.is_comm.comm ⟨p1, hp1⟩ ⟨p2, hp2⟩)
    have h0 : (p1 * p2) 0 = (p2 * p1) 0 := congr_arg (fun e : Equiv.Perm (Fin 5) => e 0) hcomm
    have hne : ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 3) : Equiv.Perm (Fin 5)) 0 ≠
        ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 3) * (Equiv.swap 0 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 5)) 0 := by decide
    exact hne h0
  have hcomm_ne : commutator A ≠ ⊤ := by
    intro htop
    have : Group.IsPerfect A := ⟨htop⟩
    exact Group.IsPerfect.not_isSolvable A hA_solv
  have hcomm_bot : commutator A = ⊥ :=
    (hSimple.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right hcomm_ne
  apply hA_not_ab
  refine ⟨⟨fun x y => ?_⟩⟩
  have hmem : ⁅x, y⁆ ∈ commutator A :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  rw [hcomm_bot, Subgroup.mem_bot] at hmem
  have heq : x * y * x⁻¹ * y⁻¹ = 1 := hmem
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = 1 * (y * x) := by rw [heq]
    _ = y * x := one_mul _

lemma fQ_not_solvableByRad (z : ℂ) (hz : aeval z fQ = 0) : z ∉ solvableByRad ℚ ℂ := by
  have h_irred := irred_fQ
  apply mt (isSolvable_gal_of_irreducible · h_irred hz)
  intro hsolv
  have hsplit : Fact ((fQ.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  have hcard : Fintype.card (fQ.rootSet ℂ) = 5 :=
    (Polynomial.card_rootSet_eq_natDegree h_irred.separable (IsAlgClosed.splits _)).trans fQ_natDegree
  let e : fQ.rootSet ℂ ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let pc : Equiv.Perm (fQ.rootSet ℂ) →* Equiv.Perm (Fin 5) :=
    { toFun := e.permCongr
      map_one' := by ext x; simp
      map_mul' := fun σ τ => by ext x; simp }
  let φ : fQ.Gal →* Equiv.Perm (Fin 5) := pc.comp (Polynomial.Gal.galActionHom fQ ℂ)
  have hinj : Function.Injective φ :=
    e.permCongr.injective.comp (Polynomial.Gal.galActionHom_injective fQ ℂ)
  have hcardH : Nat.card φ.range = Nat.card fQ.Gal :=
    Nat.card_congr (Equiv.ofBijective _ ⟨hinj.codRestrict _, φ.rangeRestrict_surjective⟩).symm
  have h3 : 3 ∣ Nat.card φ.range := by rw [hcardH]; exact three_dvd_card_gal
  have h5 : 5 ∣ Nat.card φ.range := by
    rw [hcardH]
    simpa [fQ_natDegree] using Polynomial.Gal.prime_degree_dvd_card h_irred (by rw [fQ_natDegree]; decide)
  have hsolvH : Group.IsSolvable φ.range := Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  exact not_solvable_of_dvd_15 φ.range h3 h5 hsolvH

/-!
Connecting `fQ` to `polyP` for `n = 5` and all `n ≥ 5`.
-/

def α5 : Fin 5 → ℚ := fun _ => 5
def β5 : Fin 5 → ℚ := fun i => (i.val + 1 : ℚ)

lemma polyP5_eq_fQ (t : ℝ) :
    polyP (fun i => (α5 i : ℝ)) (fun i => (β5 i : ℝ)) (1 : ℝ) t =
      -5 * aeval t fQ := by
  have hpoly : aeval t fQ = t ^ 5 - 10 * t ^ 4 + 25 * t ^ 3 + 30 * t ^ 2 - 176 * t + 154 := by
    simp [fQ, fZ, Polynomial.aeval_def]
  rw [hpoly]
  unfold polyP α5 β5
  have h0 : univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have h1 : univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have h2 : univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have h3 : univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have h4 : univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast, div_one]
  norm_num
  ring

lemma part2a :
    ∃ (α β : Fin 5 → ℚ) (x : ℚ),
      (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ Function.Injective β ∧ 0 < x ∧
      (∃ t : ℝ, polyP (fun i => (α i : ℝ)) (fun i => (β i : ℝ)) (x : ℝ) t = 0) ∧
      (∀ t : ℝ, polyP (fun i => (α i : ℝ)) (fun i => (β i : ℝ)) (x : ℝ) t = 0 →
        (t : ℂ) ∉ solvableByRad ℚ ℂ) := by
  refine ⟨α5, β5, 1, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro i; simp [α5]
  · intro i; simp only [β5]; positivity
  · intro i j h
    simp only [β5] at h
    have hval : (i.val : ℚ) = (j.val : ℚ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  · obtain ⟨_, r, hfac, _, _⟩ := part1_full 5 (by decide)
      (fun i => (α5 i : ℝ)) (fun i => (β5 i : ℝ)) (1 : ℝ)
      (fun i => by simp [α5]) (fun i => by simp only [β5]; positivity) zero_lt_one
    let k0 : Fin (distinctBeta (fun i => (β5 i : ℝ))).card :=
      ⟨0, card_distinctBeta_pos (by decide) _⟩
    refine ⟨r k0, ?_⟩
    simp only [Rat.cast_one]
    rw [hfac (r k0)]
    have h0 : ∏ k, (r k - r k0) = 0 := Finset.prod_eq_zero (mem_univ k0) (sub_self _)
    rw [h0, mul_zero]
  · intro t ht
    simp only [Rat.cast_one] at ht
    rw [polyP5_eq_fQ t] at ht
    have h0 : aeval t fQ = 0 := by linarith
    have h0C : aeval (t : ℂ) fQ = 0 := by
      have hm : (aeval t fQ : ℂ) = aeval (t : ℂ) fQ := by
        simp [fQ, fZ, Polynomial.aeval_def]
      rw [← hm, h0, Complex.ofReal_zero]
    exact fQ_not_solvableByRad (t : ℂ) h0C

lemma part2b :
    ∀ n : ℕ, 5 ≤ n →
      ∃ (α β : Fin n → ℚ) (x : ℚ),
        (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ 0 < x ∧
        ∃ t : ℝ, polyP (fun i => (α i : ℝ)) (fun i => (β i : ℝ)) (x : ℝ) t = 0 ∧
          (t : ℂ) ∉ solvableByRad ℚ ℂ := by
  intro n hn
  obtain ⟨_, r, hfac, _, _⟩ := part1_full 5 (by decide)
    (fun i => (α5 i : ℝ)) (fun i => (β5 i : ℝ)) (1 : ℝ)
    (fun i => by simp [α5]) (fun i => by simp only [β5]; positivity) zero_lt_one
  let k0 : Fin (distinctBeta (fun i => (β5 i : ℝ))).card :=
    ⟨0, card_distinctBeta_pos (by decide) _⟩
  let t : ℝ := r k0
  have ht5 : polyP (fun i => (α5 i : ℝ)) (fun i => (β5 i : ℝ)) (1 : ℝ) t = 0 := by
    rw [hfac t]
    have h0 : ∏ k, (r k - t) = 0 := Finset.prod_eq_zero (mem_univ k0) (sub_self _)
    rw [h0, mul_zero]
  have ht_nsolv : (t : ℂ) ∉ solvableByRad ℚ ℂ := by
    rw [polyP5_eq_fQ t] at ht5
    have h0 : aeval t fQ = 0 := by linarith
    have h0C : aeval (t : ℂ) fQ = 0 := by
      have hm : (aeval t fQ : ℂ) = aeval (t : ℂ) fQ := by
        simp [fQ, fZ, Polynomial.aeval_def]
      rw [← hm, h0, Complex.ofReal_zero]
    exact fQ_not_solvableByRad (t : ℂ) h0C
  have ht_ne_rat : ∀ q : ℚ, t ≠ (q : ℝ) := by
    intro q hq
    apply ht_nsolv
    rw [hq]
    have : ((q : ℝ) : ℂ) = algebraMap ℚ ℂ q := by simp
    rw [this]
    exact algebraMap_mem (solvableByRad ℚ ℂ) q
  -- From secular equation for n = 5, ∑ j : Fin 5, 1 / (j + 1 - t) = 1
  have hsec5 : ∑ j : Fin 5, (5 : ℝ) / ((β5 j : ℝ) - t) = (5 : ℝ) * 1 :=
    (secular_iff (fun i => (α5 i : ℝ)) (fun i => (β5 i : ℝ)) 1 t zero_lt_one
      (fun i => ht_ne_rat (β5 i))).mp ht5
  have hsec_unit :
      1 / (1 - t) + 1 / (2 - t) + 1 / (3 - t) + 1 / (4 - t) + 1 / (5 - t) = 1 := by
    simp only [Fin.sum_univ_five, β5, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Rat.cast_add, Rat.cast_one,
      Rat.cast_natCast, zero_add] at hsec5
    norm_num at hsec5
    have h5 : 5 * (1 / (1 - t) + 1 / (2 - t) + 1 / (3 - t) + 1 / (4 - t) + 1 / (5 - t)) = 5 := by
      linear_combination hsec5
    linarith
  -- Define α, β : Fin n → ℚ and x = 1
  let αn : Fin n → ℚ := fun i =>
    if i.val = 0 ∨ 5 ≤ i.val then (n : ℚ) / ((n : ℚ) - 4) else (n : ℚ)
  let βn : Fin n → ℚ := fun i =>
    if i.val < 5 then (i.val + 1 : ℚ) else 1
  have hn4 : (0 : ℚ) < (n : ℚ) - 4 := by
    have : (5 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
    linarith
  refine ⟨αn, βn, 1, ?_, ?_, by norm_num, t, ?_, ht_nsolv⟩
  · intro i
    dsimp only [αn]
    split_ifs
    · exact div_pos (Nat.cast_pos.mpr (by omega)) hn4
    · exact Nat.cast_pos.mpr (by omega)
  · intro i
    dsimp only [βn]
    split_ifs
    · positivity
    · norm_num
  · simp only [Rat.cast_one]
    rw [secular_iff (fun i => (αn i : ℝ)) (fun i => (βn i : ℝ)) 1 t zero_lt_one
      (fun i => ht_ne_rat (βn i))]
    -- Partition Fin n into {i | i.val = 0 ∨ 5 ≤ i.val} and {1, 2, 3, 4}
    let S1 : Finset (Fin n) := univ.filter (fun i => i.val = 0 ∨ 5 ≤ i.val)
    let S2 : Finset (Fin n) := univ.filter (fun i => ¬ (i.val = 0 ∨ 5 ≤ i.val))
    have hpart := (Finset.sum_filter_add_sum_filter_not univ
      (fun i : Fin n => i.val = 0 ∨ 5 ≤ i.val)
      (fun i : Fin n => (αn i : ℝ) / ((βn i : ℝ) - t))).symm
    rw [hpart]
    have hS2_eq : S2 = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
      ext i
      simp only [S2, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    have hS1_card : S1.card = n - 4 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n))) (p := fun i : Fin n => i.val = 0 ∨ 5 ≤ i.val)
      change S1.card + S2.card = (univ : Finset (Fin n)).card at htot
      have hS2_card : S2.card = 4 := by
        rw [hS2_eq]
        rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_singleton]
      rw [hS2_card, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hsum1 : ∑ i ∈ S1, (αn i : ℝ) / ((βn i : ℝ) - t) = (n : ℝ) / (1 - t) := by
      have hc : ∀ i ∈ S1, (αn i : ℝ) / ((βn i : ℝ) - t) =
          ((n : ℝ) / ((n : ℝ) - 4)) / (1 - t) := by
        intro i hi
        have hcond : i.val = 0 ∨ 5 ≤ i.val := (Finset.mem_filter.mp hi).2
        have hαi : (αn i : ℝ) = (n : ℝ) / ((n : ℝ) - 4) := by
          simp [αn, hcond]
        have hβi : (βn i : ℝ) = 1 := by
          rcases hcond with h0 | h5
          · simp [βn, h0]
          · simp [βn, show ¬ i.val < 5 by omega]
        rw [hαi, hβi]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hS1_card, nsmul_eq_mul]
      have hcast : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub (by omega)
      have hn4R : (n : ℝ) - 4 ≠ 0 := by
        have : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [hcast]
      field_simp
    have hsum2 : ∑ i ∈ S2, (αn i : ℝ) / ((βn i : ℝ) - t) =
        (n : ℝ) / (2 - t) + (n : ℝ) / (3 - t) + (n : ℝ) / (4 - t) + (n : ℝ) / (5 - t) := by
      rw [hS2_eq]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_singleton]
      simp only [αn, βn]
      norm_num
      ring
    change (∑ i ∈ S1, (αn i : ℝ) / ((βn i : ℝ) - t)) +
        (∑ i ∈ S2, (αn i : ℝ) / ((βn i : ℝ) - t)) = (n : ℝ) * 1
    rw [hsum1, hsum2]
    calc (n : ℝ) / (1 - t) + ((n : ℝ) / (2 - t) + (n : ℝ) / (3 - t) +
            (n : ℝ) / (4 - t) + (n : ℝ) / (5 - t))
        = (n : ℝ) * (1 / (1 - t) + 1 / (2 - t) + 1 / (3 - t) + 1 / (4 - t) + 1 / (5 - t)) := by
            ring
      _ = (n : ℝ) * 1 := by rw [hsec_unit]

end OMA.P_mo_347601_c3

theorem OMA.solution : type_of% @OMA.S_mo_347601_c3.main :=
  ⟨OMA.P_mo_347601_c3.part1_full, OMA.P_mo_347601_c3.part2a, OMA.P_mo_347601_c3.part2b⟩
