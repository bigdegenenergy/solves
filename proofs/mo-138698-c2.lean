import OMAStatements.S_mo_138698_c2
import Mathlib

-- Credit: @bigdegenenergy
open Filter Topology
open OMA.S_mo_138698_c2

namespace OMA.P_mo_138698_c2

section Helpers

private lemma strictMono_pair {i j : ℕ} (h : i < j) : StrictMono ![i, j] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma edge_eq_val {M : Type} [MetricSpace M] {L : Logic M} {k : ℕ}
    (f : Formula L k 2) (b : ℕ → Row M k) (i j : ℕ) :
    edge f (b i) (b j) = f.val (b ∘ ![i, j]) :=
  congrArg f.val (funext fun t => by fin_cases t <;> rfl)

private lemma eq_of_abs_sub_le_inv_succ {x y : ℝ}
    (h : ∀ m : ℕ, |x - y| ≤ 1 / ((m : ℝ) + 1)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  linarith [h m]

/-- Infinite Ramsey theorem for strictly increasing r-tuples of natural numbers. -/
private theorem infinite_ramsey {C : Type*} [Finite C] :
    ∀ (r : ℕ) (c : (Fin r → ℕ) → C),
      ∃ (e : ℕ → ℕ) (v : C), StrictMono e ∧
        ∀ i : Fin r → ℕ, StrictMono i → c (e ∘ i) = v
  | 0, c => by
    refine ⟨id, c Fin.elim0, strictMono_id, fun i _ => ?_⟩
    congr 1
    ext x
    exact x.elim0
  | r + 1, c => by
    have hstep : ∀ g : { f : ℕ → ℕ // StrictMono f },
        ∃ (h : ℕ → ℕ) (v : C), StrictMono h ∧
          ∀ j : Fin r → ℕ, StrictMono j →
            c (Fin.cons (g.1 0) (fun l => g.1 (h (j l) + 1))) = v := fun g =>
      infinite_ramsey r (fun j => c (Fin.cons (g.1 0) (fun l => g.1 (j l + 1))))
    let chooseH (g : { f : ℕ → ℕ // StrictMono f }) : ℕ → ℕ :=
      Classical.choose (hstep g)
    let chooseV (g : { f : ℕ → ℕ // StrictMono f }) : C :=
      Classical.choose (Classical.choose_spec (hstep g))
    have hChoose (g : { f : ℕ → ℕ // StrictMono f }) :
        StrictMono (chooseH g) ∧
          ∀ j : Fin r → ℕ, StrictMono j →
            c (Fin.cons (g.1 0) (fun l => g.1 (chooseH g (j l) + 1))) = chooseV g :=
      Classical.choose_spec (Classical.choose_spec (hstep g))
    let seq : ℕ → { f : ℕ → ℕ // StrictMono f } :=
      Nat.rec ⟨id, strictMono_id⟩ fun _ g =>
        ⟨fun m => g.1 (chooseH g m + 1),
          fun x y hxy => g.2 (Nat.add_lt_add_right ((hChoose g).1 hxy) 1)⟩
    let a : ℕ → ℕ := fun t => (seq t).1 0
    let col : ℕ → C := fun t => chooseV (seq t)
    have htail : ∀ t d m, ∃ k, (seq (t + 1 + d)).1 m = (seq t).1 (chooseH (seq t) k + 1) := by
      intro t d
      induction d with
      | zero =>
        intro m
        exact ⟨m, rfl⟩
      | succ d ih =>
        intro m
        obtain ⟨k, hk⟩ := ih (chooseH (seq (t + 1 + d)) m + 1)
        refine ⟨k, ?_⟩
        rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega]
        exact hk
    have ha_lt : ∀ t s, t < s → ∃ k, a s = (seq t).1 (chooseH (seq t) k + 1) := by
      intro t s hts
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hts
      have heq : t + d + 1 = t + 1 + d := by omega
      rw [heq]
      exact htail t d 0
    have ha_mono : StrictMono a := by
      intro t s hts
      obtain ⟨k, hk⟩ := ha_lt t s hts
      rw [hk]
      exact (seq t).2 (Nat.zero_lt_succ _)
    have hcolor_a : ∀ i : Fin (r + 1) → ℕ, StrictMono i → c (a ∘ i) = col (i 0) := by
      intro i hi
      have hmem : ∀ l : Fin r, ∃ k, a (i l.succ) = (seq (i 0)).1 (chooseH (seq (i 0)) k + 1) :=
        fun l => ha_lt (i 0) (i l.succ) (hi (Fin.succ_pos l))
      let j : Fin r → ℕ := fun l => Classical.choose (hmem l)
      have hj_eq : ∀ l : Fin r, a (i l.succ) = (seq (i 0)).1 (chooseH (seq (i 0)) (j l) + 1) :=
        fun l => Classical.choose_spec (hmem l)
      have hj_mono : StrictMono j := by
        intro l₁ l₂ hl
        have hlt : a (i l₁.succ) < a (i l₂.succ) := ha_mono (hi (Fin.succ_lt_succ_iff.mpr hl))
        rw [hj_eq l₁, hj_eq l₂] at hlt
        have h1 : chooseH (seq (i 0)) (j l₁) + 1 < chooseH (seq (i 0)) (j l₂) + 1 :=
          (seq (i 0)).2.lt_iff_lt.mp hlt
        have h2 : chooseH (seq (i 0)) (j l₁) < chooseH (seq (i 0)) (j l₂) := by omega
        exact (hChoose (seq (i 0))).1.lt_iff_lt.mp h2
      have hcons : a ∘ i = Fin.cons ((seq (i 0)).1 0) (fun l => (seq (i 0)).1 (chooseH (seq (i 0)) (j l) + 1)) := by
        ext t
        refine Fin.cases ?_ ?_ t
        · rfl
        · intro l
          exact hj_eq l
      rw [hcons]
      exact (hChoose (seq (i 0))).2 j hj_mono
    obtain ⟨v₀, hv₀⟩ := Finite.exists_infinite_fiber col
    have hinf : (col ⁻¹' {v₀}).Infinite := Set.infinite_coe_iff.mp hv₀
    let p : ℕ → ℕ := Nat.nth (· ∈ col ⁻¹' {v₀})
    have hp_mono : StrictMono p := Nat.nth_strictMono hinf
    have hp_mem : ∀ n, col (p n) = v₀ := fun n => Nat.nth_mem_of_infinite hinf n
    refine ⟨a ∘ p, v₀, ha_mono.comp hp_mono, fun i hi => ?_⟩
    have : (a ∘ p) ∘ i = a ∘ (p ∘ i) := rfl
    rw [this, hcolor_a (p ∘ i) (hp_mono.comp hi)]
    exact hp_mem (i 0)

private noncomputable def bucket (m : ℕ) (x : ℝ) : Fin (m + 2) :=
  ⟨min (m + 1) (Nat.floor (max 0 x * ((m : ℝ) + 1))), by omega⟩

private lemma abs_sub_le_of_bucket_eq {m : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (heq : bucket m x = bucket m y) :
    |x - y| ≤ 1 / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfx_le : Nat.floor (x * ((m : ℝ) + 1)) ≤ m + 1 := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [hx.2]
  have hfy_le : Nat.floor (y * ((m : ℝ) + 1)) ≤ m + 1 := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [hy.2]
  have hval : Nat.floor (x * ((m : ℝ) + 1)) = Nat.floor (y * ((m : ℝ) + 1)) := by
    have := congrArg Fin.val heq
    simp only [bucket, max_eq_right hx.1, max_eq_right hy.1,
      min_eq_right hfx_le, min_eq_right hfy_le] at this
    exact this
  set b := Nat.floor (x * ((m : ℝ) + 1))
  have hx1 : (b : ℝ) ≤ x * ((m : ℝ) + 1) := Nat.floor_le (by nlinarith [hx.1])
  have hx2 : x * ((m : ℝ) + 1) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy1 : (b : ℝ) ≤ y * ((m : ℝ) + 1) := by
    rw [hval]
    exact Nat.floor_le (by nlinarith [hy.1])
  have hy2 : y * ((m : ℝ) + 1) < (b : ℝ) + 1 := by
    rw [hval]
    exact Nat.lt_floor_add_one _
  have habs : |(x - y) * ((m : ℝ) + 1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hm_pos] at habs
  exact (le_div_iff₀ hm_pos).mpr habs

private theorem ramsey_finset {M : Type} [MetricSpace M] (L : Logic M) {k : ℕ}
    (a : ℕ → Row M k) (m : ℕ) (F₀ : Finset (Σ r, Formula L k r)) :
    ∃ e : ℕ → ℕ, StrictMono e ∧
      ∀ p ∈ F₀, ∀ i j : Fin p.1 → ℕ, StrictMono i → StrictMono j →
        |p.2.val ((a ∘ e) ∘ i) - p.2.val ((a ∘ e) ∘ j)| ≤ 1 / ((m : ℝ) + 1) := by
  classical
  induction F₀ using Finset.induction_on with
  | empty =>
    exact ⟨id, strictMono_id, fun _ hp => (Finset.notMem_empty _ hp).elim⟩
  | @insert q s _ ih =>
    obtain ⟨e₀, he₀, hs⟩ := ih
    obtain ⟨e₁, v, he₁, hv⟩ :=
      infinite_ramsey q.1 (fun i => bucket m (q.2.val ((a ∘ e₀) ∘ i)))
    refine ⟨e₀ ∘ e₁, he₀.comp he₁, fun p hp i j hi hj => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hps
    · have hi' : bucket m (p.2.val ((a ∘ e₀) ∘ (e₁ ∘ i))) = v := hv i hi
      have hj' : bucket m (p.2.val ((a ∘ e₀) ∘ (e₁ ∘ j))) = v := hv j hj
      exact abs_sub_le_of_bucket_eq (L.bounded p.2.2 _) (L.bounded p.2.2 _) (hi'.trans hj'.symm)
    · exact hs p hps (e₁ ∘ i) (e₁ ∘ j) (he₁.comp hi) (he₁.comp hj)

private theorem extract_indiscernible {M : Type} [MetricSpace M] (L : Logic M)
    (hSat : Saturated L) {k : ℕ} (a : ℕ → Row M k)
    (f₀ : Formula L k 2) (hChain : Chain (edge f₀) a) :
    ∃ a' : ℕ → Row M k, Indiscernible L a' ∧ Chain (edge f₀) a' := by
  let I := Finset (Σ r, Formula L k r) × ℕ
  let E : I → Set (ℕ → Row M k) := fun p =>
    {b | Chain (edge f₀) b ∧
      ∀ q ∈ p.1, ∀ i j : Fin q.1 → ℕ, StrictMono i → StrictMono j →
        |q.2.val (b ∘ i) - q.2.val (b ∘ j)| ≤ 1 / ((p.2 : ℝ) + 1)}
  have hne : ∀ p : I, (E p).Nonempty := by
    intro p
    obtain ⟨e, he, hE⟩ := ramsey_finset L a p.2 p.1
    refine ⟨a ∘ e, fun i j hij => hChain (e i) (e j) (he hij), hE⟩
  have hdir : Directed (· ⊇ ·) (fun p : I => E p) := by
    classical
    intro p₁ p₂
    refine ⟨(p₁.1 ∪ p₂.1, max p₁.2 p₂.2), ?_, ?_⟩
    · intro b hb
      refine ⟨hb.1, fun q hq i j hi hj => le_trans (hb.2 q (Finset.mem_union_left _ hq) i j hi hj) ?_⟩
      gcongr
      exact_mod_cast le_max_left p₁.2 p₂.2
    · intro b hb
      refine ⟨hb.1, fun q hq i j hi hj => le_trans (hb.2 q (Finset.mem_union_right _ hq) i j hi hj) ?_⟩
      gcongr
      exact_mod_cast le_max_right p₁.2 p₂.2
  have : Nonempty I := ⟨(∅, 0)⟩
  have hneBot : NeBot (⨅ p : I, 𝓟 (E p)) := by
    refine Filter.iInf_neBot_of_directed' ?_ ?_
    · intro p₁ p₂
      obtain ⟨p₃, h1, h2⟩ := hdir p₁ p₂
      exact ⟨p₃, principal_mono.mpr h1, principal_mono.mpr h2⟩
    · intro p
      exact (principal_neBot_iff.mpr (hne p))
  let u : Ultrafilter (ℕ → Row M k) := Ultrafilter.of (⨅ p : I, 𝓟 (E p))
  have hmem : ∀ p : I, E p ∈ (u : Filter (ℕ → Row M k)) := fun p =>
    Ultrafilter.of_le _ (Filter.mem_iInf_of_mem p (Filter.mem_principal_self _))
  obtain ⟨a', ha'⟩ := hSat k u
  refine ⟨a', ?_, ?_⟩
  · intro r f i j hi hj
    apply eq_of_abs_sub_le_inv_succ
    intro m
    have ht : Tendsto (fun b => |f.val (b ∘ i) - f.val (b ∘ j)|) (u : Filter _)
        (𝓝 |f.val (a' ∘ i) - f.val (a' ∘ j)|) :=
      ((ha' r f i).sub (ha' r f j)).abs
    have hev : ∀ᶠ b in (u : Filter _), |f.val (b ∘ i) - f.val (b ∘ j)| ≤ 1 / ((m : ℝ) + 1) := by
      filter_upwards [hmem ({⟨r, f⟩}, m)] with b hb
      exact hb.2 ⟨r, f⟩ (Finset.mem_singleton_self _) i j hi hj
    exact le_of_tendsto ht hev
  · intro i j hij
    have ht : Tendsto (fun b => f₀.val (b ∘ ![i, j])) (u : Filter _)
        (𝓝 (f₀.val (a' ∘ ![i, j]))) := ha' 2 f₀ ![i, j]
    have hev : ∀ᶠ b in (u : Filter _), f₀.val (b ∘ ![i, j]) = 0 := by
      filter_upwards [hmem (∅, 0)] with b hb
      rw [← edge_eq_val]
      exact hb.1 i j hij
    rw [edge_eq_val]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private theorem cyclic_of_forall_finset_approx {M : Type} [MetricSpace M] (L : Logic M)
    (hSat : Saturated L) {k : ℕ} (a : ℕ → Row M k) (S : Set (Formula L k 2))
    (n : ℕ) (hn : 1 ≤ n)
    (hApprox : ∀ (s : Finset (Formula L k 2)), (↑s : Set _) ⊆ S →
      ∀ δ : ℝ, 0 < δ → ApproxCyclic L a s n δ) :
    Cyclic L a S n := by
  let I := { s : Finset (Formula L k 2) // (↑s : Set _) ⊆ S } × ℕ
  let E : I → Set (ℕ → Row M k) := fun p =>
    {b | ∀ i : Fin n, ∀ f ∈ p.1.1,
      |edge f (b i.val) (b (finRotate n i).val) - edge f (a 0) (a 1)| ≤ 1 / ((p.2 : ℝ) + 1)}
  have hne : ∀ p : I, (E p).Nonempty := by
    intro p
    obtain ⟨x, hx⟩ := hApprox p.1.1 p.1.2 (1 / ((p.2 : ℝ) + 1)) (by positivity)
    let b : ℕ → Row M k := fun t => if h : t < n then x ⟨t, h⟩ else x ⟨0, hn⟩
    refine ⟨b, fun i f hf => ?_⟩
    have h1 : b i.val = x i := by simp [b, i.isLt]
    have h2 : b (finRotate n i).val = x (finRotate n i) := by simp [b, (finRotate n i).isLt]
    rw [h1, h2]
    exact le_of_lt (hx i f hf)
  have hdir : Directed (· ⊇ ·) E := by
    classical
    intro p₁ p₂
    refine ⟨(⟨p₁.1.1 ∪ p₂.1.1, by simp [Set.union_subset_iff, p₁.1.2, p₂.1.2]⟩, max p₁.2 p₂.2), ?_, ?_⟩
    · intro b hb i f hf
      refine le_trans (hb i f (Finset.mem_union_left _ hf)) ?_
      gcongr
      exact_mod_cast le_max_left p₁.2 p₂.2
    · intro b hb i f hf
      refine le_trans (hb i f (Finset.mem_union_right _ hf)) ?_
      gcongr
      exact_mod_cast le_max_right p₁.2 p₂.2
  have : Nonempty I := ⟨(⟨∅, by simp⟩, 0)⟩
  have hneBot : NeBot (⨅ p : I, 𝓟 (E p)) := by
    refine Filter.iInf_neBot_of_directed' ?_ ?_
    · intro p₁ p₂
      obtain ⟨p₃, h1, h2⟩ := hdir p₁ p₂
      exact ⟨p₃, principal_mono.mpr h1, principal_mono.mpr h2⟩
    · intro p
      exact principal_neBot_iff.mpr (hne p)
  let u : Ultrafilter (ℕ → Row M k) := Ultrafilter.of (⨅ p : I, 𝓟 (E p))
  have hmem : ∀ p : I, E p ∈ (u : Filter (ℕ → Row M k)) := fun p =>
    Ultrafilter.of_le _ (Filter.mem_iInf_of_mem p (Filter.mem_principal_self _))
  obtain ⟨b₀, hb₀⟩ := hSat k u
  refine ⟨fun i => b₀ i.val, fun i f hf => ?_⟩
  apply eq_of_abs_sub_le_inv_succ
  intro m
  have ht : Tendsto (fun b => |f.val (b ∘ ![i.val, (finRotate n i).val]) - edge f (a 0) (a 1)|)
      (u : Filter _) (𝓝 |edge f (b₀ i.val) (b₀ (finRotate n i).val) - edge f (a 0) (a 1)|) := by
    rw [edge_eq_val f b₀]
    exact ((hb₀ 2 f ![i.val, (finRotate n i).val]).sub tendsto_const_nhds).abs
  have hev : ∀ᶠ b in (u : Filter _),
      |f.val (b ∘ ![i.val, (finRotate n i).val]) - edge f (a 0) (a 1)| ≤ 1 / ((m : ℝ) + 1) := by
    have hsub : (↑({f} : Finset (Formula L k 2)) : Set _) ⊆ S := by
      simpa using hf
    filter_upwards [hmem (⟨{f}, hsub⟩, m)] with b hb
    rw [← edge_eq_val]
    exact hb i f (Finset.mem_singleton_self f)
  exact le_of_tendsto ht hev

private theorem exists_formula_of_finset {M : Type} [MetricSpace M] (L : Logic M)
    {k : ℕ} (a : ℕ → Row M k) (hInd : Indiscernible L a)
    (s : Finset (Formula L k 2)) :
    ∃ f : Formula L k 2, Chain (edge f) a ∧
      ∀ (x y : Row M k) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
        (∃ h ∈ s, δ ≤ |edge h x y - edge h (a 0) (a 1)|) → δ ≤ edge f x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Env M k 2 => (0 : ℝ)) ∈ L.forms k 2 :=
      L.conn (fun _ : Fin 0 → ℝ => 0) continuous_const
        (fun _ _ => ⟨le_rfl, zero_le_one⟩) Fin.elim0 (fun i => i.elim0)
    refine ⟨⟨_, h0⟩, fun _ _ _ => rfl, fun _ _ _ _ _ ⟨_, hh, _⟩ => (Finset.notMem_empty _ hh).elim⟩
  | @insert h t _ ih =>
    obtain ⟨f₂, hf₂_chain, hf₂_lb⟩ := ih
    let c := edge h (a 0) (a 1)
    let g₁ : (Fin 1 → ℝ) → ℝ := fun z => min 1 |z 0 - c|
    have hg₁_cont : Continuous g₁ :=
      continuous_const.min (((continuous_apply 0).sub continuous_const).abs)
    have hg₁_bdd : ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → g₁ z ∈ Set.Icc (0 : ℝ) 1 :=
      fun z _ => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
    have hf₁_mem : (fun x => min 1 |h.val x - c|) ∈ L.forms k 2 :=
      L.conn g₁ hg₁_cont hg₁_bdd ![h.val] (fun i => by fin_cases i; exact h.2)
    let f₁ : Formula L k 2 := ⟨_, hf₁_mem⟩
    let g₂ : (Fin 2 → ℝ) → ℝ := fun z => max (z 0) (z 1)
    have hg₂_cont : Continuous g₂ := (continuous_apply 0).max (continuous_apply 1)
    have hg₂_bdd : ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → g₂ z ∈ Set.Icc (0 : ℝ) 1 :=
      fun z hz => ⟨le_max_of_le_left (hz 0).1, max_le (hz 0).2 (hz 1).2⟩
    have hf_mem : (fun x => max (f₁.val x) (f₂.val x)) ∈ L.forms k 2 :=
      L.conn g₂ hg₂_cont hg₂_bdd ![f₁.val, f₂.val] (fun i => by fin_cases i; exact f₁.2; exact f₂.2)
    refine ⟨⟨_, hf_mem⟩, ?_, ?_⟩
    · intro i j hij
      have heq : edge h (a i) (a j) = c := by
        rw [edge_eq_val, show c = h.val (a ∘ ![0, 1]) from edge_eq_val h a 0 1]
        exact hInd 2 h ![i, j] ![0, 1] (strictMono_pair hij) (strictMono_pair Nat.zero_lt_one)
      have h1 : edge f₁ (a i) (a j) = 0 := by
        show min 1 |edge h (a i) (a j) - c| = 0
        rw [heq, sub_self, abs_zero, min_eq_right zero_le_one]
      have h2 : edge f₂ (a i) (a j) = 0 := hf₂_chain i j hij
      show max (edge f₁ (a i) (a j)) (edge f₂ (a i) (a j)) = 0
      rw [h1, h2, max_self]
    · intro x y δ hδ0 hδ1 ⟨h', hh', hle⟩
      rcases Finset.mem_insert.mp hh' with rfl | ht
      · refine le_trans ?_ (le_max_left (edge f₁ x y) (edge f₂ x y))
        exact le_min hδ1 hle
      · refine le_trans (hf₂_lb x y δ hδ0 hδ1 ⟨h', ht, hle⟩) ?_
        exact le_max_right (edge f₁ x y) (edge f₂ x y)

private theorem shift_formula {M : Type} [MetricSpace M] (L : Logic M) {k : ℕ}
    (f : Formula L k 2) (r : ℝ) (hr : 0 ≤ r) :
    ∃ f' : Formula L k 2, ∀ x y, edge f' x y = max 0 (edge f x y - r) := by
  let g : (Fin 1 → ℝ) → ℝ := fun z => max 0 (z 0 - r)
  have hg_cont : Continuous g :=
    continuous_const.max ((continuous_apply 0).sub continuous_const)
  have hg_bdd : ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → g z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hz 0).2])⟩
  have hmem : (fun x => max 0 (f.val x - r)) ∈ L.forms k 2 :=
    L.conn g hg_cont hg_bdd ![f.val] (fun i => by fin_cases i; exact f.2)
  exact ⟨⟨_, hmem⟩, fun _ _ => rfl⟩

private lemma gap_one_of_gap_three {A : Type} {p : A → A → ℝ} {ε : ℝ}
    (h3 : Gap p 3 ε) : Gap p 1 ε := by
  intro x
  obtain ⟨i, hi⟩ := h3 (fun _ => x 0)
  refine ⟨0, ?_⟩
  have h0 : finRotate 1 0 = 0 := Subsingleton.elim _ _
  simpa [h0] using hi

private lemma gap_two_of_gap_four {A : Type} {p : A → A → ℝ} {ε : ℝ}
    (h4 : Gap p 4 ε) : Gap p 2 ε := by
  intro x
  let y : Fin 4 → A := ![x 0, x 1, x 0, x 1]
  obtain ⟨i, hi⟩ := h4 y
  have hr20 : finRotate 2 0 = 1 := by decide
  have hr21 : finRotate 2 1 = 0 := by decide
  have hr40 : finRotate 4 0 = 1 := by decide
  have hr41 : finRotate 4 1 = 2 := by decide
  have hr42 : finRotate 4 2 = 3 := by decide
  have hr43 : finRotate 4 3 = 0 := by decide
  fin_cases i
  · refine ⟨0, ?_⟩
    rw [hr20]
    exact (by simpa [y, hr40] using hi)
  · refine ⟨1, ?_⟩
    rw [hr21]
    exact (by simpa [y, hr41] using hi)
  · refine ⟨0, ?_⟩
    rw [hr20]
    exact (by simpa [y, hr42] using hi)
  · refine ⟨1, ?_⟩
    rw [hr21]
    exact (by simpa [y, hr43] using hi)

private theorem sopn_iff_indisc_not_cyclic {M : Type} [MetricSpace M] [Nonempty M]
    (L : Logic M) (hSat : Saturated L) (n : ℕ) (hn : 3 ≤ n) :
    SOPn L n ↔
      ∃ (k : ℕ) (a : ℕ → Row M k), Indiscernible L a ∧ ¬ Cyclic L a Set.univ n := by
  constructor
  · rintro ⟨k, f, a, hChain, ε, hε, hGap⟩
    obtain ⟨a', hInd, hChain'⟩ := extract_indiscernible L hSat a f hChain
    refine ⟨k, a', hInd, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨i, hi⟩ := hGap x
    have h0 := hx i f (Set.mem_univ f)
    rw [hChain' 0 1 Nat.zero_lt_one] at h0
    linarith
  · rintro ⟨k, a, hInd, hNC⟩
    have hEx : ∃ (s : Finset (Formula L k 2)) (δ : ℝ), 0 < δ ∧ ¬ ApproxCyclic L a s n δ := by
      by_contra hall
      push_neg at hall
      exact hNC (cyclic_of_forall_finset_approx L hSat a Set.univ n (by omega)
        (fun s _ δ hδ => hall s δ hδ))
    obtain ⟨s, δ, hδ, hNA⟩ := hEx
    obtain ⟨f, hChain, hlb⟩ := exists_formula_of_finset L a hInd s
    refine ⟨k, f, a, hChain, min 1 δ, lt_min zero_lt_one hδ, fun x => ?_⟩
    have hNot : ∃ i, ∃ h ∈ s, δ ≤ |edge h (x i) (x (finRotate n i)) - edge h (a 0) (a 1)| := by
      by_contra hnone
      push Not at hnone
      exact hNA ⟨x, hnone⟩
    obtain ⟨i, h, hs, hle⟩ := hNot
    refine ⟨i, hlb (x i) (x (finRotate n i)) (min 1 δ) (le_min zero_le_one hδ.le) (min_le_left _ _) ?_⟩
    exact ⟨h, hs, le_trans (min_le_right _ _) hle⟩

private theorem proposed_iff_indisc_finset_not_cyclic {M : Type} [MetricSpace M] [Nonempty M]
    (L : Logic M) (hSat : Saturated L) :
    Proposed L ↔ ∃ (k : ℕ) (a : ℕ → Row M k), Indiscernible L a ∧
      ∃ s : Finset (Formula L k 2), ∀ n : ℕ, 3 ≤ n → ¬ Cyclic L a ↑s n := by
  constructor
  · rintro ⟨k, f, a, hChain, hGap⟩
    obtain ⟨a', hInd, hChain'⟩ := extract_indiscernible L hSat a f hChain
    refine ⟨k, a', hInd, {f}, fun n hn ⟨x, hx⟩ => ?_⟩
    obtain ⟨ε, hε, hGn⟩ := hGap n hn
    obtain ⟨i, hi⟩ := hGn x
    have h0 := hx i f (by simp)
    rw [hChain' 0 1 Nat.zero_lt_one] at h0
    linarith
  · rintro ⟨k, a, hInd, s, hNC⟩
    obtain ⟨f, hChain, hlb⟩ := exists_formula_of_finset L a hInd s
    refine ⟨k, f, a, hChain, fun n hn => ?_⟩
    have hEx : ∃ δ : ℝ, 0 < δ ∧ ¬ ApproxCyclic L a s n δ := by
      by_contra hall
      push_neg at hall
      refine hNC n hn (cyclic_of_forall_finset_approx L hSat a ↑s n (by omega) ?_)
      intro s' hs' δ hδ
      obtain ⟨x, hx⟩ := hall δ hδ
      exact ⟨x, fun i h hh => hx i h (hs' hh)⟩
    obtain ⟨δ, hδ, hNA⟩ := hEx
    refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun x => ?_⟩
    have hNot : ∃ i, ∃ h ∈ s, δ ≤ |edge h (x i) (x (finRotate n i)) - edge h (a 0) (a 1)| := by
      by_contra hnone
      push Not at hnone
      exact hNA ⟨x, hnone⟩
    obtain ⟨i, h, hs, hle⟩ := hNot
    refine ⟨i, hlb (x i) (x (finRotate n i)) (min 1 δ) (le_min zero_le_one hδ.le) (min_le_left _ _) ?_⟩
    exact ⟨h, hs, le_trans (min_le_right _ _) hle⟩

private theorem fullyFinite_iff_indisc_finset_not_approx {M : Type} [MetricSpace M] [Nonempty M]
    (L : Logic M) (hSat : Saturated L) :
    FullyFinite L ↔ ∃ (k : ℕ) (a : ℕ → Row M k), Indiscernible L a ∧
      ∃ (s : Finset (Formula L k 2)) (δ : ℝ), 0 < δ ∧
        ∀ n : ℕ, 1 ≤ n → ¬ ApproxCyclic L a s n δ := by
  constructor
  · rintro ⟨k, f, a, hChain, ε, hε, hGap⟩
    obtain ⟨a', hInd, hChain'⟩ := extract_indiscernible L hSat a f hChain
    refine ⟨k, a', hInd, {f}, ε, hε, fun n hn ⟨x, hx⟩ => ?_⟩
    obtain ⟨i, hi⟩ := hGap n hn x
    have hlt := hx i f (Finset.mem_singleton_self f)
    rw [hChain' 0 1 Nat.zero_lt_one, sub_zero] at hlt
    linarith [le_abs_self (edge f (x i) (x (finRotate n i)))]
  · rintro ⟨k, a, hInd, s, δ, hδ, hNA⟩
    obtain ⟨f, hChain, hlb⟩ := exists_formula_of_finset L a hInd s
    refine ⟨k, f, a, hChain, min 1 δ, lt_min zero_lt_one hδ, fun n hn x => ?_⟩
    have hNot : ∃ i, ∃ h ∈ s, δ ≤ |edge h (x i) (x (finRotate n i)) - edge h (a 0) (a 1)| := by
      by_contra hnone
      push Not at hnone
      exact hNA n hn ⟨x, hnone⟩
    obtain ⟨i, h, hs, hle⟩ := hNot
    refine ⟨i, hlb (x i) (x (finRotate n i)) (min 1 δ) (le_min zero_le_one hδ.le) (min_le_left _ _) ?_⟩
    exact ⟨h, hs, le_trans (min_le_right _ _) hle⟩

private theorem chain_gap_iff_thresholds {M : Type} [MetricSpace M]
    (L : Logic M) (N : Set ℕ) :
    (∃ (k : ℕ) (f : Formula L k 2) (a : ℕ → Row M k),
      Chain (edge f) a ∧ ∃ ε > 0, ∀ n ∈ N, Gap (edge f) n ε) ↔
    Thresholds L N := by
  constructor
  · rintro ⟨k, f, a, hChain, ε, hε, hGap⟩
    refine ⟨k, f, a, ε / 2, ε, by linarith, by linarith, fun i j hij => ?_, hGap⟩
    rw [hChain i j hij]
    linarith
  · rintro ⟨k, f, a, r, s, hr, hrs, hle, hGap⟩
    obtain ⟨f', hf'⟩ := shift_formula L f r hr.le
    refine ⟨k, f', a, ?_, s - r, by linarith, fun n hn x => ?_⟩
    · intro i j hij
      rw [hf']
      exact max_eq_left (sub_nonpos.mpr (hle i j hij))
    · obtain ⟨i, hi⟩ := hGap n hn x
      refine ⟨i, ?_⟩
      rw [hf']
      exact le_trans (by linarith) (le_max_right 0 _)

private lemma finRotate_iterate_val {n : ℕ} (hn : 0 < n) (v : Fin n) (t : ℕ) :
    ((finRotate n)^[t] v).val = (v.val + t) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction t with
  | zero => simp [Nat.mod_eq_of_lt v.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_succ_apply, Fin.val_add, ih, Fin.val_one',
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma finRotate_iterate_self {n : ℕ} (hn : 0 < n) (v : Fin n) :
    (finRotate n)^[n] v = v := by
  ext
  rw [finRotate_iterate_val hn v n, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

private def witnessType : Type := ℕ ⊕ (Σ m : ℕ, Fin (m + 3))

private lemma witness_discrete_space :
    ∃ (d : MetricSpace witnessType), CompleteSpace witnessType ∧
      (∀ x y : witnessType, x ≠ y → @dist witnessType d.toDist x y = 1) := by
  classical
  let d : MetricSpace witnessType :=
    { dist := fun x y => if x = y then 0 else 1
      dist_self := fun x => if_pos rfl
      dist_comm := fun x y => by
        by_cases h : x = y
        · simp [h]
        · have h' : y ≠ x := Ne.symm h
          simp [h, h']
      dist_triangle := fun x y z => by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
          simp_all
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hne
        simp [hne] at h }
  letI := d
  have hc : CompleteSpace witnessType := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_⟩
    have hlt : dist (u n) (u N) < 1 := hN n hn N le_rfl
    by_contra hne
    have : dist (u n) (u N) = 1 := if_neg hne
    linarith
  exact ⟨d, hc, fun x y hxy => if_neg hxy⟩

private theorem witness_separation : WitnessSeparation := by
  classical
  obtain ⟨d, hc, hdisc⟩ := witness_discrete_space
  letI : MetricSpace witnessType := d
  haveI : CompleteSpace witnessType := hc
  have : Nonempty witnessType := ⟨Sum.inl 0⟩
  have hCount : Countable witnessType := by
    unfold witnessType
    infer_instance
  let K : Logic witnessType :=
    { forms := fun k r => { f : Env witnessType k r → ℝ | ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 }
      bounded := fun hf x => hf x
      uniform := fun _ => by
        rw [Metric.uniformContinuous_iff]
        intro ε hε
        refine ⟨1, zero_lt_one, fun {x y} hxy => ?_⟩
        have heq : x = y := by
          ext i j
          have h1 : dist (x i j) (y i j) ≤ dist x y := by
            calc dist (x i j) (y i j)
                ≤ dist (x i) (y i) := dist_le_pi_dist (x i) (y i) j
              _ ≤ dist x y := dist_le_pi_dist x y i
          by_contra hne
          have h2 : dist (x i j) (y i j) = 1 := hdisc _ _ hne
          linarith
        simp [heq, hε]
      metric := fun _ _ i j x => by
        by_cases h : x i.1 i.2 = x j.1 j.2
        · simp [h]
        · simp [hdisc _ _ h]
      subst := fun hf _ _ _ x => hf _
      conn := fun _ _ hg _ hf x => hg _ (fun i => hf i x)
      quant := fun {k r f} hf i j x => by
        have hbdd : BddBelow (Set.range fun z : witnessType =>
            f (Function.update x i (Function.update (x i) j z))) :=
          ⟨0, fun _ ⟨z, hz⟩ => hz ▸ (hf _).1⟩
        exact ⟨le_ciInf fun z => (hf _).1,
          le_trans (ciInf_le hbdd (Sum.inl 0)) (hf _).2⟩ }
  let p : witnessType → witnessType → ℝ := fun u v =>
    match u, v with
    | Sum.inl i, Sum.inl j => if i < j then 0 else 1
    | Sum.inr ⟨m, i⟩, Sum.inr ⟨m', j⟩ =>
      if h : m = m' then
        if h ▸ j = finRotate (m + 3) i then 1 / ((m : ℝ) + 3) else 1
      else 1
    | _, _ => 1
  have hp_bdd : ∀ u v, p u v ∈ Set.Icc (0 : ℝ) 1 := by
    intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        dsimp [p]
        split_ifs <;> norm_num
      | inr _ => simp [p]
    | inr u =>
      cases v with
      | inl _ => simp [p]
      | inr v =>
        rcases u with ⟨m, i⟩
        rcases v with ⟨m', j⟩
        dsimp [p]
        split_ifs
        · constructor
          · positivity
          · rw [div_le_one (by positivity)]
            linarith
        · norm_num
        · norm_num
  let f : Formula K 1 2 := ⟨fun x => p (x 0 0) (x 1 0), fun x => hp_bdd _ _⟩
  let a : ℕ → Row witnessType 1 := fun i _ => Sum.inl i
  refine ⟨witnessType, d, hc, K, f, a, hCount, hdisc, ?_, ?_, ?_⟩
  · intro i j hij
    change p (Sum.inl i) (Sum.inl j) = 0
    simp [p, hij]
  · intro n hn
    refine ⟨1 / (n : ℝ), by positivity, fun x => ?_⟩
    by_contra hnone
    push Not at hnone
    have hlt : ∀ i : Fin n, p (x i 0) (x (finRotate n i) 0) < 1 / (n : ℝ) := hnone
    have hlt1 : ∀ i : Fin n, p (x i 0) (x (finRotate n i) 0) < 1 := fun i =>
      lt_of_lt_of_le (hlt i) ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ n)))
    let i₀ : Fin n := ⟨0, by omega⟩
    cases h0 : x i₀ 0 with
    | inl k₀ =>
      have hinl : ∀ t : ℕ, ∃ k : ℕ, x ((finRotate n)^[t] i₀) 0 = Sum.inl k := by
        intro t
        induction t with
        | zero => exact ⟨k₀, by simpa using h0⟩
        | succ t ih =>
          obtain ⟨k, hk⟩ := ih
          have hstep := hlt1 ((finRotate n)^[t] i₀)
          rw [Function.iterate_succ_apply']
          cases hv : x (finRotate n ((finRotate n)^[t] i₀)) 0 with
          | inl k' => exact ⟨k', rfl⟩
          | inr _ =>
            rw [hk, hv] at hstep
            simp [p] at hstep
      have hinc : ∀ t : ℕ, ∀ k₁ k₂ : ℕ,
          x ((finRotate n)^[t] i₀) 0 = Sum.inl k₁ →
          x ((finRotate n)^[t + 1] i₀) 0 = Sum.inl k₂ → k₁ < k₂ := by
        intro t k₁ k₂ h1 h2
        have hstep := hlt1 ((finRotate n)^[t] i₀)
        rw [Function.iterate_succ_apply'] at h2
        rw [h1, h2] at hstep
        simp only [p] at hstep
        by_contra hge
        simp [hge] at hstep
      have hmono : ∀ t : ℕ, ∀ k₁ k₂ : ℕ, 0 < t →
          x i₀ 0 = Sum.inl k₁ → x ((finRotate n)^[t] i₀) 0 = Sum.inl k₂ → k₁ < k₂ := by
        intro t
        induction t with
        | zero => intro _ _ ht; omega
        | succ t ih =>
          intro k₁ k₂ _ h1 h2
          cases t with
          | zero => exact hinc 0 k₁ k₂ h1 h2
          | succ t =>
            obtain ⟨km, hm⟩ := hinl (t + 1)
            exact lt_trans (ih k₁ km (Nat.succ_pos t) h1 hm) (hinc (t + 1) km k₂ hm h2)
      have hcyc : (finRotate n)^[n] i₀ = i₀ :=
        finRotate_iterate_self (by omega) i₀
      have hbad := hmono n k₀ k₀ (by omega) h0 (by rw [hcyc]; exact h0)
      omega
    | inr s₀ =>
      rcases s₀ with ⟨m, v₀⟩
      have hsame : ∀ t : ℕ, ∃ v : Fin (m + 3),
          x ((finRotate n)^[t] i₀) 0 = Sum.inr ⟨m, v⟩ := by
        intro t
        induction t with
        | zero => exact ⟨v₀, by simpa using h0⟩
        | succ t ih =>
          obtain ⟨v, hv⟩ := ih
          have hstep := hlt1 ((finRotate n)^[t] i₀)
          rw [Function.iterate_succ_apply']
          cases hw : x (finRotate n ((finRotate n)^[t] i₀)) 0 with
          | inl _ =>
            rw [hv, hw] at hstep
            simp [p] at hstep
          | inr w =>
            rcases w with ⟨m', w'⟩
            rw [hv, hw] at hstep
            by_cases hm : m = m'
            · subst hm
              exact ⟨w', rfl⟩
            · simp [p, hm] at hstep
      have hmlt : n < m + 3 := by
        have hstep := hlt i₀
        obtain ⟨v₁, hv₁⟩ := hsame 1
        rw [h0] at hstep
        simp only [Function.iterate_one] at hv₁
        rw [hv₁] at hstep
        simp only [p, dite_true] at hstep
        split_ifs at hstep with heq
        · have h1 : (n : ℝ) < (m : ℝ) + 3 := by
            have := (one_div_lt_one_div (by positivity : (0 : ℝ) < (m : ℝ) + 3)
              (by positivity : (0 : ℝ) < (n : ℝ))).mp hstep
            exact this
          exact_mod_cast h1
        · have : (1 : ℝ) < 1 / (n : ℝ) := hstep
          have : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ n))
          linarith
      have hrot : ∀ t : ℕ, x ((finRotate n)^[t] i₀) 0 = Sum.inr ⟨m, (finRotate (m + 3))^[t] v₀⟩ := by
        intro t
        induction t with
        | zero => simpa using h0
        | succ t ih =>
          obtain ⟨v, hv⟩ := hsame (t + 1)
          have hstep := hlt1 ((finRotate n)^[t] i₀)
          rw [Function.iterate_succ_apply'] at hv ⊢
          rw [ih, hv] at hstep
          simp only [p, dite_true] at hstep
          split_ifs at hstep with heq
          · rw [hv, heq, Function.iterate_succ_apply']
          · norm_num at hstep
      have hcyc_n : (finRotate n)^[n] i₀ = i₀ :=
        finRotate_iterate_self (by omega) i₀
      have hcyc_m : (finRotate (m + 3))^[n] v₀ = v₀ := by
        have h1 := hrot n
        rw [hcyc_n, h0] at h1
        have h2 := Sum.inr.inj h1.symm
        exact eq_of_heq (Sigma.mk.inj h2).2
      have hmod : (v₀.val + n) % (m + 3) = v₀.val := by
        have := congrArg Fin.val hcyc_m
        rw [finRotate_iterate_val (by omega)] at this
        exact this
      have hdvd : (m + 3) ∣ n := by
        have h1 : (v₀.val + n) % (m + 3) = v₀.val % (m + 3) := by
          rw [hmod, Nat.mod_eq_of_lt v₀.isLt]
        exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h1.symm |> fun h => by
          simpa using h
      have hle : m + 3 ≤ n := Nat.le_of_dvd (by omega) hdvd
      omega
  · intro g hg hg0 ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hm' : 1 / ((m : ℝ) + 3) < δ := by
      refine lt_of_le_of_lt ?_ hm
      gcongr
      norm_num
    refine ⟨m + 3, by omega, fun hGap => ?_⟩
    obtain ⟨i, hi⟩ := hGap (fun j _ => Sum.inr ⟨m, j⟩)
    dsimp only at hi
    have hedge : edge f (fun _ : Fin 1 => Sum.inr ⟨m, i⟩)
        (fun _ : Fin 1 => Sum.inr ⟨m, finRotate (m + 3) i⟩) =
        1 / ((m : ℝ) + 3) := by
      change p (Sum.inr ⟨m, i⟩) (Sum.inr ⟨m, finRotate (m + 3) i⟩) = 1 / ((m : ℝ) + 3)
      simp [p]
    change ε ≤ g (edge f (fun _ : Fin 1 => Sum.inr ⟨m, i⟩)
      (fun _ : Fin 1 => Sum.inr ⟨m, finRotate (m + 3) i⟩)) at hi
    rw [hedge] at hi
    have hdist : dist (g (1 / ((m : ℝ) + 3))) (g 0) < ε := by
      apply hclose
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hm'
    rw [hg0, Real.dist_eq, sub_zero] at hdist
    linarith [le_abs_self (g (1 / ((m : ℝ) + 3)))]

end Helpers

end OMA.P_mo_138698_c2

theorem OMA.solution : type_of% @OMA.S_mo_138698_c2.main := by
  refine ⟨fun {M} _ _ _ L hSat => ?_, OMA.P_mo_138698_c2.witness_separation⟩
  refine ⟨OMA.P_mo_138698_c2.sopn_iff_indisc_not_cyclic L hSat,
          OMA.P_mo_138698_c2.proposed_iff_indisc_finset_not_cyclic L hSat,
          OMA.P_mo_138698_c2.fullyFinite_iff_indisc_finset_not_approx L hSat,
          ?_, ?_, ?_⟩
  · intro n hn
    exact (OMA.P_mo_138698_c2.chain_gap_iff_thresholds L {n}).trans Iff.rfl |> fun h => by
      simpa [SOPn] using h
  · rw [← OMA.P_mo_138698_c2.chain_gap_iff_thresholds L {n | 3 ≤ n}]
    constructor
    · rintro ⟨k, f, a, hChain, ε, hε, hGap⟩
      exact ⟨k, f, a, hChain, ε, hε, fun n hn => hGap n (by dsimp at hn; omega)⟩
    · rintro ⟨k, f, a, hChain, ε, hε, hGap⟩
      refine ⟨k, f, a, hChain, ε, hε, fun n hn => ?_⟩
      match n with
      | 0 => omega
      | 1 => exact OMA.P_mo_138698_c2.gap_one_of_gap_three (hGap 3 (by simp))
      | 2 => exact OMA.P_mo_138698_c2.gap_two_of_gap_four (hGap 4 (by simp))
      | n + 3 => exact hGap (n + 3) (by simp)
  · rintro ⟨k, f, a, hChain, ε, hε, hGap⟩
    exact ⟨k, f, a, hChain, fun n hn => ⟨ε, hε, hGap n (by omega)⟩⟩
