import OMAStatements.S_mo_445087_c3
import Mathlib

/-!
Proof of MathOverflow 445087 (`mo-445087-c3`):
Explicit cubical mod-2 2-chains and overlapping regular homotopies for Johnson's
band-change homologies in the unit tangent bundle `UM M` (both Case 2 antiparallel,
Fig. 4, and Case 1 parallel, Fig. 3, plus global closed-curve consequences).

The planar angle-lifting, Hopf Umlaufsatz, and `bridge_angle_pi` lemmas in
`OMA.P_mo_445087_c3` are reused from `mo-445087-c2`.
-/

open OMA.S_mo_445087_c3
open Manifold
open Bundle (RiemannianBundle)
open scoped ContDiff unitInterval Real

namespace OMA.P_mo_445087_c3

section ModBAndChain2Helpers

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma chains_add_self (a : Chains X) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by simp
    _ = ((1 : ZMod 2) + 1) • a := by rw [add_smul]
    _ = (2 : ZMod 2) • a := by norm_num
    _ = 0 := by rw [h, zero_smul]

private lemma chains_sub_eq_add (a b : Chains X) : a - b = a + b := by
  have h : (-b) = b :=
    eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_comm] using chains_add_self (-b))
  rw [sub_eq_add_neg, h]

private lemma modb_add_self (a : ModB X) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by simp
    _ = ((1 : ZMod 2) + 1) • a := by rw [add_smul]
    _ = (2 : ZMod 2) • a := by norm_num
    _ = 0 := by rw [h, zero_smul]

private lemma modb_sub_eq_add (a b : ModB X) : a - b = a + b := by
  have h : (-b) = b :=
    eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_comm] using modb_add_self (-b))
  rw [sub_eq_add_neg, h]

private lemma modb_eq_of_add_eq_zero {a b : ModB X} (h : a + b = 0) : a = b := by
  calc a = a + 0 := (add_zero _).symm
    _ = a + (b + b) := by rw [modb_add_self]
    _ = (a + b) + b := by rw [add_assoc]
    _ = 0 + b := by rw [h]
    _ = b := zero_add _

private lemma bdry2_nil : bdry2 ([] : List (I × I → X)) ([] : List X) = 0 := by
  simp [bdry2]

private lemma bdry2_append (s₁ s₂ : List (I × I → X)) (d₁ d₂ : List X) :
    bdry2 (s₁ ++ s₂) (d₁ ++ d₂) = bdry2 s₁ d₁ + bdry2 s₂ d₂ := by
  simp only [bdry2, List.map_append, List.sum_append]
  abel

private lemma bdry2_single_sq (H : I × I → X) : bdry2 [H] [] = sqBdry H := by
  simp [bdry2]

private lemma valid2_append {s₁ s₂ : List (I × I → X)} {d₁ d₂ : List X} {c₁ c₂ : Chains X}
    (h1 : Valid2 s₁ d₁ c₁) (h2 : Valid2 s₂ d₂ c₂) :
    Valid2 (s₁ ++ s₂) (d₁ ++ d₂) (c₁ + c₂) := by
  refine ⟨fun H hH => ?_, by rw [bdry2_append, h1.2, h2.2]⟩
  rcases List.mem_append.mp hH with hm | hm
  · exact h1.1 H hm
  · exact h2.1 H hm

private lemma valid2_modb_zero {sq : List (I × I → X)} {deg : List X} {c : Chains X}
    (h : Valid2 sq deg c) : (Submodule.Quotient.mk c : ModB X) = 0 := by
  rw [← h.2, Submodule.Quotient.mk_eq_zero, bdry2]
  refine Submodule.add_mem _ ?_ ?_
  · have hsq : ∀ l : List (I × I → X), (∀ H ∈ l, Continuous H) → (l.map sqBdry).sum ∈ boundaries X := by
      intro l hl
      induction l with
      | nil => simpa using Submodule.zero_mem (boundaries X)
      | cons H t ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Submodule.add_mem _ ?_ (ih fun K hK => hl K (List.mem_cons_of_mem _ hK))
        have hH := hl H (List.mem_cons_self ..)
        have hmem : (gen (fun t => H (0, t)) + gen (fun t => H (1, t))) -
            (gen (fun s => H (s, 0)) + gen (fun s => H (s, 1))) ∈ boundaries X :=
          Submodule.subset_span (Or.inr ⟨H, hH, rfl⟩)
        simpa [sqBdry, chains_sub_eq_add] using hmem
    exact hsq sq h.1
  · have hdeg : ∀ l : List X, (l.map (fun p => gen (fun _ : I => p))).sum ∈ boundaries X := by
      intro l
      induction l with
      | nil => simpa using Submodule.zero_mem (boundaries X)
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨p, rfl⟩)) ih
    exact hdeg deg

private lemma exists_chain2_of_mem_boundaries {c : Chains X} (hc : c ∈ boundaries X) :
    ∃ sq deg, Valid2 sq deg c := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro x (⟨p, rfl⟩ | ⟨H, hH, rfl⟩)
    · exact ⟨[], [p], fun _ h => by simp at h, by simp [bdry2]⟩
    · exact ⟨[H], [], fun K hK => by rcases List.mem_singleton.mp hK with rfl; exact hH,
        by simp [bdry2, sqBdry, chains_sub_eq_add]⟩
  · exact ⟨[], [], fun _ h => by simp at h, bdry2_nil⟩
  · rintro x y _ _ ⟨s1, d1, h1⟩ ⟨s2, d2, h2⟩
    exact ⟨s1 ++ s2, d1 ++ d2, valid2_append h1 h2⟩
  · rintro r x _ ⟨s, d, h⟩
    match r with
    | ⟨0, _⟩ =>
      exact ⟨[], [], fun _ hm => by simp at hm,
        by rw [bdry2_nil]; exact (zero_smul (ZMod 2) _).symm⟩
    | ⟨1, _⟩ => exact ⟨s, d, h.1, by rw [h.2]; exact (one_smul (ZMod 2) _).symm⟩

private lemma exists_chain2_of_modb_zero {c : Chains X}
    (h : (Submodule.Quotient.mk c : ModB X) = 0) :
    ∃ sq deg, Valid2 sq deg c :=
  exists_chain2_of_mem_boundaries ((Submodule.Quotient.mk_eq_zero (boundaries X)).mp h)

private lemma continuous_sp (a b : I) : Continuous (sp a b) := by
  unfold sp
  exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _

private lemma continuous_divSq {c : I → X} (hc : Continuous c) (a m b : I) :
    Continuous (divSq c a m b) := by
  unfold divSq sp
  refine hc.comp (Continuous.subtype_mk ?_ _)
  have h1 : Continuous (fun p : I × I => (1 - (p.1 : ℝ)) * (a : ℝ) + (p.1 : ℝ) * (m : ℝ)) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul h1).add
    ((continuous_subtype_val.comp continuous_snd).mul continuous_const)

private lemma subP_zero_one (c : I → X) : subP c 0 1 = c := by
  funext t; dsimp [subP, sp]; congr 1; ext; simp

private lemma sqBdry_divSq (c : I → X) (a m b : I) :
    sqBdry (divSq c a m b) =
      gen (subP c a b) + gen (subP c m b) + gen (subP c a m) + gen (fun _ : I => c b) := by
  have h0t : (fun t : I => divSq c a m b (0, t)) = subP c a b := by
    funext t; dsimp [divSq, subP, sp]; congr 1; ext; simp
  have h1t : (fun t : I => divSq c a m b (1, t)) = subP c m b := by
    funext t; dsimp [divSq, subP, sp]; congr 1; ext; simp
  have hs0 : (fun s : I => divSq c a m b (s, 0)) = subP c a m := by
    funext s; dsimp [divSq, subP, sp]; congr 1; ext; simp
  have hs1 : (fun s : I => divSq c a m b (s, 1)) = fun _ : I => c b := by
    funext s; dsimp [divSq, sp]; congr 1; ext; simp
  unfold sqBdry
  rw [h0t, h1t, hs0, hs1]
  abel

private lemma continuous_revP {c : I → X} (hc : Continuous c) : Continuous (revP c) :=
  hc.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)

private lemma revP_revP (c : I → X) : revP (revP c) = c := by
  funext t; dsimp [revP]; congr 1; ext; dsimp; ring

private lemma continuous_revSq {c : I → X} (hc : Continuous c) : Continuous (revSq c) := by
  unfold revSq
  refine hc.comp (Continuous.subtype_mk ?_ _)
  exact ((continuous_subtype_val.comp continuous_snd).sub
    (continuous_subtype_val.comp continuous_fst)).max continuous_const

private lemma sqBdry_revSq (c : I → X) : sqBdry (revSq c) = gen c + gen (revP c) := by
  have h0t : (fun t : I => revSq c (0, t)) = c := by
    funext t; dsimp [revSq]; congr 1; ext; simp [t.2.1]
  have h1t : (fun t : I => revSq c (1, t)) = fun _ : I => c 0 := by
    funext t; dsimp [revSq]; congr 1; ext; simp [t.2.2]
  have hs0 : (fun s : I => revSq c (s, 0)) = fun _ : I => c 0 := by
    funext s; dsimp [revSq]; congr 1; ext; simp [s.2.1]
  have hs1 : (fun s : I => revSq c (s, 1)) = revP c := by
    funext s; dsimp [revSq, revP]; congr 1; ext; simp [s.2.2]
  unfold sqBdry
  rw [h0t, h1t, hs0, hs1]
  have hself : gen (fun _ : I => c 0) + gen (fun _ : I => c 0) = 0 := chains_add_self _
  calc (gen c + gen (fun _ : I => c 0)) + (gen (fun _ : I => c 0) + gen (revP c))
      = (gen (fun _ : I => c 0) + gen (fun _ : I => c 0)) + (gen c + gen (revP c)) := by abel
    _ = gen c + gen (revP c) := by rw [hself, zero_add]

private lemma sqBdry_homRel {a b : I → X} {H : I × I → X} (h : HomRel a b H) :
    sqBdry H = gen a + gen b + gen (fun _ : I => a 0) + gen (fun _ : I => a 1) := by
  rcases h with ⟨_, h0, h1, hs0, hs1⟩
  unfold sqBdry
  rw [funext h0, funext h1, funext hs0, funext hs1]
  abel

private lemma valid2_r2Sq {u v x y C : I → X} {t₁ t₂ : I}
    (hu : Continuous u) (hv : Continuous v) (hx : Continuous x) (hy : Continuous y) (hC : Continuous C)
    (hcut : Cut2 u v x y C t₁ t₂) :
    Valid2 (r2Sq u v x y C t₁ t₂) [x 1, y 1, C 1] (gen u + gen v + gen x + gen y + gen C) := by
  rcases hcut with ⟨hx1, hx2, hy1, hy2, hC1, hC2⟩
  refine ⟨?_, ?_⟩
  · intro H hH
    simp only [r2Sq, List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact continuous_divSq hu 0 t₁ 1
    · exact continuous_divSq hu t₁ t₂ 1
    · exact continuous_divSq hv 0 t₁ 1
    · exact continuous_divSq hv t₁ t₂ 1
    · exact continuous_divSq hx 0 half 1
    · exact continuous_divSq hy 0 half 1
    · exact continuous_divSq hC 0 half 1
  · simp only [bdry2, r2Sq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sqBdry_divSq, subP_zero_one]
    rw [hx1, hx2, hy1, hy2, hC1, hC2]
    have h1 : gen (subP u t₁ 1) + gen (subP u t₁ 1) = 0 := chains_add_self _
    have h2 : gen (subP v t₁ 1) + gen (subP v t₁ 1) = 0 := chains_add_self _
    have h3 : gen (subP u 0 t₁) + gen (subP u 0 t₁) = 0 := chains_add_self _
    have h4 : gen (subP v 0 t₁) + gen (subP v 0 t₁) = 0 := chains_add_self _
    have h5 : gen (subP u t₁ t₂) + gen (subP u t₁ t₂) = 0 := chains_add_self _
    have h6 : gen (subP v t₁ t₂) + gen (subP v t₁ t₂) = 0 := chains_add_self _
    have h7 : gen (subP u t₂ 1) + gen (subP u t₂ 1) = 0 := chains_add_self _
    have h8 : gen (subP v t₂ 1) + gen (subP v t₂ 1) = 0 := chains_add_self _
    have h9 : gen (fun _ : I => u 1) + gen (fun _ : I => u 1) = 0 := chains_add_self _
    have h10 : gen (fun _ : I => v 1) + gen (fun _ : I => v 1) = 0 := chains_add_self _
    have h11 : gen (fun _ : I => x 1) + gen (fun _ : I => x 1) = 0 := chains_add_self _
    have h12 : gen (fun _ : I => y 1) + gen (fun _ : I => y 1) = 0 := chains_add_self _
    have h13 : gen (fun _ : I => C 1) + gen (fun _ : I => C 1) = 0 := chains_add_self _
    have hsum :
        (gen u + gen (subP u t₁ 1) + gen (subP u 0 t₁) + gen (fun _ : I => u 1)) +
        ((gen (subP u t₁ 1) + gen (subP u t₂ 1) + gen (subP u t₁ t₂) + gen (fun _ : I => u 1)) +
        ((gen v + gen (subP v t₁ 1) + gen (subP v 0 t₁) + gen (fun _ : I => v 1)) +
        ((gen (subP v t₁ 1) + gen (subP v t₂ 1) + gen (subP v t₁ t₂) + gen (fun _ : I => v 1)) +
        ((gen x + gen (subP v t₂ 1) + gen (subP u 0 t₁) + gen (fun _ : I => x 1)) +
        ((gen y + gen (subP u t₂ 1) + gen (subP v 0 t₁) + gen (fun _ : I => y 1)) +
        (gen C + gen (subP v t₁ t₂) + gen (subP u t₁ t₂) + gen (fun _ : I => C 1))))))) +
        (gen (fun _ : I => x 1) + (gen (fun _ : I => y 1) + gen (fun _ : I => C 1))) =
        (gen (subP u t₁ 1) + gen (subP u t₁ 1)) + (gen (subP v t₁ 1) + gen (subP v t₁ 1)) +
        (gen (subP u 0 t₁) + gen (subP u 0 t₁)) + (gen (subP v 0 t₁) + gen (subP v 0 t₁)) +
        (gen (subP u t₁ t₂) + gen (subP u t₁ t₂)) + (gen (subP v t₁ t₂) + gen (subP v t₁ t₂)) +
        (gen (subP u t₂ 1) + gen (subP u t₂ 1)) + (gen (subP v t₂ 1) + gen (subP v t₂ 1)) +
        (gen (fun _ : I => u 1) + gen (fun _ : I => u 1)) +
        (gen (fun _ : I => v 1) + gen (fun _ : I => v 1)) +
        (gen (fun _ : I => x 1) + gen (fun _ : I => x 1)) +
        (gen (fun _ : I => y 1) + gen (fun _ : I => y 1)) +
        (gen (fun _ : I => C 1) + gen (fun _ : I => C 1)) +
        (gen u + gen v + gen x + gen y + gen C) := by abel
    rw [hsum, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    simp

private lemma valid2_r1Sq {a b c d : I → X}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hcut : Cut1 a b c d) :
    Valid2 (r1Sq a b c d) [] (gen a + gen b + gen c + gen d) := by
  rcases hcut with ⟨hc1, hc2, hd1, hd2⟩
  have hcb : c 1 = b 1 := by
    have := congr_fun hc2 1
    dsimp [subP, sp] at this
    simpa using this
  have hda : d 1 = a 1 := by
    have := congr_fun hd2 1
    dsimp [subP, sp] at this
    simpa using this
  refine ⟨?_, ?_⟩
  · intro H hH
    simp only [r1Sq, List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl
    · exact continuous_divSq ha 0 half 1
    · exact continuous_divSq hb 0 half 1
    · exact continuous_divSq hc 0 half 1
    · exact continuous_divSq hd 0 half 1
  · simp only [bdry2, r1Sq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sqBdry_divSq, subP_zero_one]
    rw [hc1, hc2, hd1, hd2, hcb, hda]
    have h1 : gen (subP a 0 half) + gen (subP a 0 half) = 0 := chains_add_self _
    have h2 : gen (subP a half 1) + gen (subP a half 1) = 0 := chains_add_self _
    have h3 : gen (subP b 0 half) + gen (subP b 0 half) = 0 := chains_add_self _
    have h4 : gen (subP b half 1) + gen (subP b half 1) = 0 := chains_add_self _
    have h5 : gen (fun _ : I => a 1) + gen (fun _ : I => a 1) = 0 := chains_add_self _
    have h6 : gen (fun _ : I => b 1) + gen (fun _ : I => b 1) = 0 := chains_add_self _
    have hsum :
        (gen a + gen (subP a half 1) + gen (subP a 0 half) + gen (fun _ : I => a 1)) +
        ((gen b + gen (subP b half 1) + gen (subP b 0 half) + gen (fun _ : I => b 1)) +
        ((gen c + gen (subP b half 1) + gen (subP a 0 half) + gen (fun _ : I => b 1)) +
        (gen d + gen (subP a half 1) + gen (subP b 0 half) + gen (fun _ : I => a 1)))) =
        (gen (subP a 0 half) + gen (subP a 0 half)) +
        (gen (subP a half 1) + gen (subP a half 1)) +
        (gen (subP b 0 half) + gen (subP b 0 half)) +
        (gen (subP b half 1) + gen (subP b half 1)) +
        (gen (fun _ : I => a 1) + gen (fun _ : I => a 1)) +
        (gen (fun _ : I => b 1) + gen (fun _ : I => b 1)) +
        (gen a + gen b + gen c + gen d) := by abel
    rw [hsum, h1, h2, h3, h4, h5, h6]
    simp

private lemma edge_const (p : X) : edge (fun _ : I => p) = 0 := by
  rw [edge, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨p, rfl⟩)

private lemma edge_eq_of_square (H : I × I → X) (hH : Continuous H) :
    edge (fun t => H (0, t)) + edge (fun t => H (1, t)) =
      edge (fun s => H (s, 0)) + edge (fun s => H (s, 1)) := by
  have hmem : (gen (fun t => H (0, t)) + gen (fun t => H (1, t))) -
      (gen (fun s => H (s, 0)) + gen (fun s => H (s, 1))) ∈ boundaries X :=
    Submodule.subset_span (Or.inr ⟨H, hH, rfl⟩)
  have hzero : (Submodule.Quotient.mk
      ((gen (fun t => H (0, t)) + gen (fun t => H (1, t))) -
        (gen (fun s => H (s, 0)) + gen (fun s => H (s, 1)))) : ModB X) = 0 := by
    rwa [Submodule.Quotient.mk_eq_zero]
  simpa [edge, sub_eq_zero, map_add, map_sub] using hzero

private lemma edge_eq_of_homotopy_rel (H : I × I → X) (hH : Continuous H)
    {p₀ p₁ : X} (h0 : ∀ s : I, H (s, 0) = p₀) (h1 : ∀ s : I, H (s, 1) = p₁) :
    edge (fun t => H (0, t)) = edge (fun t => H (1, t)) := by
  have hsq := edge_eq_of_square H hH
  have h0' : (fun s : I => H (s, 0)) = fun _ => p₀ := funext h0
  have h1' : (fun s : I => H (s, 1)) = fun _ => p₁ := funext h1
  rw [h0', h1', edge_const, edge_const, add_zero] at hsq
  exact modb_eq_of_add_eq_zero hsq

private lemma edge_eq_of_isHomotopyRel {a b : I → X} {H : I × I → X}
    (h : HomRel a b H) : edge a = edge b := by
  rcases h with ⟨hH, h0, h1, hs0, hs1⟩
  have h' := edge_eq_of_homotopy_rel H hH hs0 hs1
  rwa [funext h0, funext h1] at h'

private def splitL (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : I) : I :=
  ⟨r * s.1, ⟨mul_nonneg hr0 s.2.1, by nlinarith [s.2.1, s.2.2]⟩⟩

private def splitR (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : I) : I :=
  ⟨r + t.1 * (1 - r), ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩⟩

private lemma edge_split (c : I → X) (hc : Continuous c)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    edge c = edge (fun s : I => c (splitL r hr0 hr1 s)) +
      edge (fun t : I => c (splitR r hr0 hr1 t)) := by
  let H : I × I → X := fun p =>
    c ⟨r * p.1.1 + p.2.1 * (1 - r * p.1.1),
      ⟨by
        have h1 : 0 ≤ r * p.1.1 := mul_nonneg hr0 p.1.2.1
        have h2 : r * p.1.1 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
        nlinarith [p.2.2.1, p.2.2.2],
       by
        have h1 : 0 ≤ r * p.1.1 := mul_nonneg hr0 p.1.2.1
        have h2 : r * p.1.1 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
        nlinarith [p.2.2.1, p.2.2.2]⟩⟩
  have hH : Continuous H := by
    refine hc.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))
  have hsq := edge_eq_of_square H hH
  have h0t : (fun t : I => H (0, t)) = c := by
    ext t; dsimp [H]; congr 1; ext; dsimp; ring
  have h1t : (fun t : I => H (1, t)) = fun t : I => c (splitR r hr0 hr1 t) := by
    ext t; dsimp [H, splitR]; congr 1; ext; dsimp; ring
  have hs0 : (fun s : I => H (s, 0)) = fun s : I => c (splitL r hr0 hr1 s) := by
    ext s; dsimp [H, splitL]; congr 1; ext; dsimp; ring
  have hs1 : (fun s : I => H (s, 1)) = fun _ : I => c 1 := by
    ext s; dsimp [H]; congr 1; ext; dsimp; ring
  rw [h0t, h1t, hs0, hs1, edge_const, add_zero] at hsq
  calc edge c = edge c + 0 := (add_zero _).symm
    _ = edge c + (edge (fun t : I => c (splitR r hr0 hr1 t)) +
          edge (fun t : I => c (splitR r hr0 hr1 t))) := by rw [modb_add_self]
    _ = (edge c + edge (fun t : I => c (splitR r hr0 hr1 t))) +
          edge (fun t : I => c (splitR r hr0 hr1 t)) := by rw [add_assoc]
    _ = edge (fun s : I => c (splitL r hr0 hr1 s)) +
          edge (fun t : I => c (splitR r hr0 hr1 t)) := by rw [hsq]

private lemma edge_rev (a : I → X) (ha : Continuous a) :
    edge a = edge (fun s : I => a ⟨1 - s.1, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩) := by
  let H : I × I → X := fun p =>
    a ⟨max (p.2.1 - p.1.1) 0,
      ⟨le_max_right _ _, max_le (by linarith [p.1.2.1, p.2.2.2]) zero_le_one⟩⟩
  have hH : Continuous H := by
    refine ha.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst)).max continuous_const
  have hsq := edge_eq_of_square H hH
  have h0t : (fun t : I => H (0, t)) = a := by
    ext t; dsimp [H]; congr 1; ext; dsimp; rw [sub_zero, max_eq_left t.2.1]
  have h1t : (fun t : I => H (1, t)) = fun _ : I => a 0 := by
    ext t; dsimp [H]; congr 1; ext; dsimp; exact max_eq_right (by linarith [t.2.2])
  have hs0 : (fun s : I => H (s, 0)) = fun _ : I => a 0 := by
    ext s; dsimp [H]; congr 1; ext; dsimp; exact max_eq_right (by linarith [s.2.1])
  have hs1 : (fun s : I => H (s, 1)) =
      fun s : I => a ⟨1 - s.1, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩ := by
    ext s; dsimp [H]; congr 1; ext; dsimp; exact max_eq_left (by linarith [s.2.2])
  rw [h0t, h1t, hs0, hs1, edge_const, add_zero, zero_add] at hsq
  exact hsq

private lemma edge_concat (a b : I → X) (ha : Continuous a) (hb : Continuous b)
    (hab : a 1 = b 0) :
    edge (fun t : I =>
      if h : (t : ℝ) ≤ 1 / 2
      then a ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩
      else b ⟨2 * t.1 - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩) = edge a + edge b := by
  let c : I → X := fun t =>
    if h : (t : ℝ) ≤ 1 / 2
    then a ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩
    else b ⟨2 * t.1 - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
  have hc : Continuous c := by
    have hcont1 : ContinuousOn (fun t : I =>
        a ⟨max 0 (min 1 (2 * t.1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
        {t : I | t.1 ≤ 1 / 2} := by
      refine (ha.comp ?_).continuousOn
      exact (continuous_const.max (continuous_const.min (continuous_const.mul continuous_subtype_val))).subtype_mk _
    have hcont2 : ContinuousOn (fun t : I =>
        b ⟨max 0 (min 1 (2 * t.1 - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
        {t : I | 1 / 2 ≤ t.1} := by
      refine (hb.comp ?_).continuousOn
      exact (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_subtype_val).sub continuous_const))).subtype_mk _
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hcl1 : IsClosed {t : I | t.1 ≤ 1 / 2} := isClosed_le continuous_subtype_val continuous_const
    have hcl2 : IsClosed {t : I | 1 / 2 ≤ t.1} := isClosed_le continuous_const continuous_subtype_val
    have hunion : ContinuousOn c ({t : I | t.1 ≤ 1 / 2} ∪ {t : I | 1 / 2 ≤ t.1}) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
      · refine hcont1.congr fun u hu => ?_
        have hu' : (u : ℝ) ≤ 1 / 2 := hu
        dsimp [c]; rw [dif_pos hu']
        congr 1; ext; dsimp
        rw [min_eq_right (by linarith), max_eq_right (by linarith [u.2.1])]
      · refine hcont2.congr fun u hu => ?_
        have hu' : (1 / 2 : ℝ) ≤ u := hu
        dsimp [c]; split_ifs with hlt
        · have heq : (u : ℝ) = 1 / 2 := le_antisymm hlt hu'
          have ha1 : (⟨2 * u.1, ⟨by linarith [u.2.1], by linarith⟩⟩ : I) = 1 := by
            ext; dsimp; linarith
          have hb0 : (⟨max 0 (min 1 (2 * u.1 - 1)),
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : I) = 0 := by
            ext; dsimp; rw [heq]; norm_num
          rw [ha1, hb0, hab]
        · congr 1; ext; dsimp
          rw [min_eq_right (by linarith [u.2.2]), max_eq_right (by linarith)]
    have hfull : ({t : I | t.1 ≤ 1 / 2} ∪ {t : I | 1 / 2 ≤ t.1} : Set I) = Set.univ := by
      ext u; simp [le_total]
    rw [hfull] at hunion
    exact hunion.continuousAt Filter.univ_mem
  have hsp := edge_split c hc (r := 1 / 2) (by norm_num) (by norm_num)
  have hl : (fun s : I => c (splitL (1 / 2) (by norm_num) (by norm_num) s)) = a := by
    ext s; dsimp [c, splitL]
    rw [dif_pos (by linarith [s.2.2])]
    congr 1; ext; dsimp; ring
  have hr : (fun t : I => c (splitR (1 / 2) (by norm_num) (by norm_num) t)) = b := by
    ext t; dsimp [c, splitR]
    by_cases ht : t.1 = 0
    · rw [dif_pos (by linarith)]
      have ha1 : (⟨2 * (1 / 2 + t.1 * (1 - 1 / 2)), ⟨by nlinarith [t.2.1], by linarith⟩⟩ : I) = 1 := by
        ext; dsimp; linarith
      have ht0 : t = 0 := by ext; exact ht
      rw [ha1, ht0, hab]
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      rw [dif_neg (by linarith)]
      congr 1; ext; dsimp; ring
  rw [hl, hr] at hsp
  exact hsp

private noncomputable def mapModB (f : Y → X) (hf : Continuous f) : ModB Y →ₗ[ZMod 2] ModB X :=
  Submodule.mapQ (boundaries Y) (boundaries X)
    (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun a : I → Y => f ∘ a))
    (by
      refine Submodule.span_le.mpr ?_
      rintro c (⟨p, rfl⟩ | ⟨H, hH, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨f p, by
          simp [gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨f ∘ H, hf.comp hH, by
          simp [gen, Finsupp.lmapDomain_apply, map_sub, map_add, Finsupp.mapDomain_single]; rfl⟩))

private lemma mapModB_edge (f : Y → X) (hf : Continuous f) (a : I → Y) :
    mapModB f hf (edge a) = edge (f ∘ a) := by
  change Submodule.Quotient.mk (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun g : I → Y => f ∘ g) (gen a)) =
    Submodule.Quotient.mk (gen (f ∘ a))
  congr 1
  simp [gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma shift_to_origin
    (L : Plane → Plane → X) (hL : ContinuousOn (fun z : Plane × Plane => L z.1 z.2) {z | z.2 ≠ 0})
    (γ : I → Plane) (hγ : Continuous γ) (v : I → Plane) (hv : Continuous v) (hvne : ∀ t, v t ≠ 0) :
    edge (fun t : I => L (γ t) (v t)) + edge (fun t : I => L 0 (v t)) =
      edge (fun s : I => L ((1 - s.1) • γ 0) (v 0)) +
      edge (fun s : I => L ((1 - s.1) • γ 1) (v 1)) := by
  let H : I × I → X := fun p => L ((1 - p.1.1) • γ p.2) (v p.2)
  have hH : Continuous H := by
    have hmap : Continuous (fun p : I × I => ((1 - p.1.1) • γ p.2, v p.2)) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hγ.comp continuous_snd)).prodMk (hv.comp continuous_snd)
    exact hL.comp_continuous hmap (fun p => hvne p.2)
  have hsq := edge_eq_of_square H hH
  have h0 : (fun t : I => H (0, t)) = fun t : I => L (γ t) (v t) := by ext t; simp [H]
  have h1 : (fun t : I => H (1, t)) = fun t : I => L 0 (v t) := by ext t; simp [H]
  rwa [h0, h1] at hsq

end ModBAndChain2Helpers

section BandChartHelpers

open Manifold Bundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]

private lemma negUM_negUM (v : UM M) : negUM M (negUM M v) = v := by
  apply Subtype.ext
  cases v with
  | mk val hv =>
    cases val with
    | mk pt vec =>
      simp only [negUM]
      congr 1
      exact neg_neg vec

private lemma push_smul_pos (B : BandChart M) {p v : Plane} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    B.push p (r • v) = B.push p v := by
  obtain ⟨r₁, hr₁, h1⟩ := B.forward p (r • v) (smul_ne_zero hr.ne' hv)
  obtain ⟨r₂, hr₂, h2⟩ := B.forward p v hv
  set w := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p v
  have hw : w ≠ 0 := by
    intro h0
    have hzero : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p 0 = 0 := map_zero _
    have hinj := (B.regular p).1
    exact hv (hinj (h0.trans hzero.symm))
  have hm : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p (r • v) = r • w :=
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p).map_smul r v
  have h1' : (B.push p (r • v)).val = ⟨B.φ p, (r₁ * r) • w⟩ := by
    rw [h1, hm, smul_smul]
  have hnorm1 : ‖(r₁ * r) • w‖ = 1 := by
    have h := (B.push p (r • v)).2
    rw [h1'] at h
    exact h
  have hnorm2 : ‖r₂ • w‖ = 1 := by
    have h := (B.push p v).2
    rw [h2] at h
    exact h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hr₁ hr)] at hnorm1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂] at hnorm2
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hreq : r₁ * r = r₂ := mul_right_cancel₀ hwn (hnorm1.trans hnorm2.symm)
  apply Subtype.ext
  rw [h1', h2, hreq]

private lemma push_neg (B : BandChart M) {p v : Plane} (hv : v ≠ 0) :
    B.push p (-v) = negUM M (B.push p v) := by
  obtain ⟨r₁, hr₁, h1⟩ := B.forward p (-v) (neg_ne_zero.mpr hv)
  obtain ⟨r₂, hr₂, h2⟩ := B.forward p v hv
  set w := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p v
  have hw : w ≠ 0 := by
    intro h0
    have hzero : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p 0 = 0 := map_zero _
    exact hv ((B.regular p).1 (h0.trans hzero.symm))
  have hm : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p (-v) = -w :=
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) B.φ p).map_neg v
  have h1' : (B.push p (-v)).val = ⟨B.φ p, -(r₁ • w)⟩ := by
    rw [h1, hm, smul_neg]
  have hnorm1 : ‖-(r₁ • w)‖ = 1 := by
    have h := (B.push p (-v)).2
    rw [h1'] at h
    exact h
  have hnorm2 : ‖r₂ • w‖ = 1 := by
    have h := (B.push p v).2
    rw [h2] at h
    exact h
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁] at hnorm1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂] at hnorm2
  have hreq : r₁ = r₂ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) (hnorm1.trans hnorm2.symm)
  apply Subtype.ext
  rw [h1', hreq]
  change (⟨B.φ p, -(r₂ • w)⟩ : TangentBundle 𝓘(ℝ, Plane) M) = ⟨(B.push p v).1.1, -(B.push p v).1.2⟩
  cases hv_eq : (B.push p v).val with
  | mk pt vec =>
    rw [hv_eq] at h2
    cases h2
    rfl

private lemma hasDerivAt_piecewise {f g f' g' : ℝ → Plane} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hval : f c = g c) (hder : f' c = g' c) (t : ℝ) :
    HasDerivAt (fun u => if u ≤ c then f u else g u) (if t ≤ c then f' t else g' t) t := by
  by_cases hlt : t < c
  · rw [if_pos hlt.le]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with u hu
    exact if_pos hu.le
  · by_cases hgt : c < t
    · rw [if_neg (not_le.mpr hgt)]
      refine (hg t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with u hu
      exact if_neg (not_le.mpr hu)
    · have htc : t = c := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst htc
      rw [if_pos le_rfl]
      have hL : HasDerivWithinAt (fun u => if u ≤ t then f u else g u) (f' t) (Set.Iic t) t := by
        refine (hf t).hasDerivWithinAt.congr (fun u hu => if_pos hu) (if_pos le_rfl)
      have hR : HasDerivWithinAt (fun u => if u ≤ t then f u else g u) (f' t) (Set.Ici t) t := by
        rw [hder]
        refine (hg t).hasDerivWithinAt.congr (fun u hu => ?_) (by rw [if_pos le_rfl, hval])
        by_cases hle : u ≤ t
        · have heq : u = t := le_antisymm hle hu
          subst heq; rw [if_pos le_rfl, hval]
        · exact if_neg hle
      have hunion := hL.union hR
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion

private lemma continuous_piecewise {f g : ℝ → Plane} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hval : f c = g c) :
    Continuous (fun u => if u ≤ c then f u else g u) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hcl1 : IsClosed (Set.Iic c) := isClosed_Iic
  have hcl2 : IsClosed (Set.Ici c) := isClosed_Ici
  have hu : ContinuousOn (fun u => if u ≤ c then f u else g u) (Set.Iic c ∪ Set.Ici c) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · exact hf.continuousOn.congr (fun u hu => if_pos hu)
    · refine hg.continuousOn.congr (fun u hu => ?_)
      by_cases hle : u ≤ c
      · have heq : u = c := le_antisymm hle hu
        subst heq; rw [if_pos le_rfl, hval]
      · exact if_neg hle
  rw [Set.Iic_union_Ici] at hu
  exact hu.continuousAt Filter.univ_mem

end BandChartHelpers

section AngleLift

private noncomputable def unitExp (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

private lemma unitExp_eq_cos_sin (θ : ℝ) :
    unitExp θ = ⟨Real.cos θ, Real.sin θ⟩ := by
  unfold unitExp
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re θ
  · exact Complex.exp_ofReal_mul_I_im θ

private lemma norm_unitExp (θ : ℝ) : ‖unitExp θ‖ = 1 := by
  unfold unitExp
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma unitExp_zero : unitExp 0 = 1 := by simp [unitExp]
private lemma unitExp_pi : unitExp π = -1 := by
  rw [unitExp_eq_cos_sin]; apply Complex.ext <;> simp
private lemma unitExp_two_pi : unitExp (2 * π) = 1 := by
  rw [unitExp_eq_cos_sin]; apply Complex.ext <;> simp
private lemma unitExp_add (a b : ℝ) : unitExp (a + b) = unitExp a * unitExp b := by
  unfold unitExp; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
private lemma unitExp_sub (a b : ℝ) : unitExp (a - b) = unitExp a / unitExp b := by
  unfold unitExp; rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private lemma unitExp_eq_unitExp_iff (a b : ℝ) :
    unitExp a = unitExp b ↔ ∃ k : ℤ, a - b = k * (2 * π) := by
  unfold unitExp
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : ((a - b : ℝ) : ℂ) * Complex.I = ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination hk
    have hmul := mul_right_cancel₀ Complex.I_ne_zero this
    exact_mod_cast hmul
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h' : ((a - b : ℝ) : ℂ) = ((k * (2 * π) : ℝ) : ℂ) := by exact_mod_cast hk
    push_cast at h'
    linear_combination h' * Complex.I

private lemma unitExp_eq_one_iff (a : ℝ) :
    unitExp a = 1 ↔ ∃ k : ℤ, a = k * (2 * π) := by
  simpa [unitExp_zero] using unitExp_eq_unitExp_iff a 0

private lemma continuous_unitExp : Continuous unitExp := by
  unfold unitExp
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma re_div_pos_of_norm_sub_lt {z w : ℂ} (hw : w ≠ 0) (h : ‖z - w‖ < ‖w‖) :
    0 < (z / w).re := by
  have h1 : ‖z / w - 1‖ < 1 := by
    have : z / w - 1 = (z - w) / w := by field_simp
    rw [this, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hw)).mpr h
  have hre : |(z / w - 1).re| < 1 :=
    lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
  simp only [Complex.sub_re, Complex.one_re, abs_lt] at hre
  linarith

private lemma slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Or.inl hz

private lemma unitExp_arg_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    unitExp (Complex.arg z) = z / (‖z‖ : ℂ) := by
  unfold unitExp
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [eq_div_iff hn, mul_comm]
  exact h

private lemma norm_sub_eq_norm_div_norm {z w : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    unitExp (Complex.arg (z / w)) = (z / (‖z‖ : ℂ)) / (w / (‖w‖ : ℂ)) := by
  rw [unitExp_arg_eq_div_norm (div_ne_zero hz hw)]
  rw [norm_div, Complex.ofReal_div]
  field_simp [norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hw]

private lemma angle_lift_unique {S : Set ℝ} (hS : IsPreconnected S) {θ₁ θ₂ : ℝ → ℝ}
    (h1 : ContinuousOn θ₁ S) (h2 : ContinuousOn θ₂ S)
    (heq : ∀ t ∈ S, unitExp (θ₁ t) = unitExp (θ₂ t))
    {t₀ : ℝ} (ht0 : t₀ ∈ S) (hinit : θ₁ t₀ = θ₂ t₀) :
    ∀ t ∈ S, θ₁ t = θ₂ t := by
  have hdiff_cont : ContinuousOn (fun t => (θ₁ t - θ₂ t) / (2 * π)) S :=
    (h1.sub h2).div_const _
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hint : ∀ t ∈ S, ∃ k : ℤ, (θ₁ t - θ₂ t) / (2 * π) = k := by
    intro t ht
    obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp (heq t ht)
    exact ⟨k, by rw [hk]; field_simp [hpi]⟩
  have hconn := hS.image _ hdiff_cont
  have h0mem : (0 : ℝ) ∈ (fun t => (θ₁ t - θ₂ t) / (2 * π)) '' S :=
    ⟨t₀, ht0, by dsimp; rw [hinit]; simp⟩
  intro t ht
  obtain ⟨k, hk⟩ := hint t ht
  have hsub_eq : (θ₁ t - θ₂ t) / (2 * π) = 0 := by
    by_contra hne
    rw [hk] at hne
    have hkne : (k : ℝ) ≠ 0 := hne
    have hmem : (k : ℝ) ∈ (fun t => (θ₁ t - θ₂ t) / (2 * π)) '' S := ⟨t, ht, hk⟩
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have : (-(1 / 2 : ℝ)) ∈ (fun t => (θ₁ t - θ₂ t) / (2 * π)) '' S :=
        hconn.Icc_subset hmem h0mem ⟨by
          have hk_int : k < 0 := by exact_mod_cast hlt
          have : k ≤ -1 := Int.le_sub_one_of_lt hk_int
          have : (k : ℝ) ≤ -1 := by exact_mod_cast this
          linarith, by linarith⟩
      rcases this with ⟨u, hu, huval⟩
      obtain ⟨m, hm⟩ := hint u hu
      dsimp at huval; rw [hm] at huval
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      have hm2 : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 0)
      omega
    · have : ((1 / 2 : ℝ)) ∈ (fun t => (θ₁ t - θ₂ t) / (2 * π)) '' S :=
        hconn.Icc_subset h0mem hmem ⟨by linarith, by
          have hk_int : 0 < k := by exact_mod_cast hgt
          have : (1 : ℤ) ≤ k := Int.add_one_le_of_lt hk_int
          have : (1 : ℝ) ≤ k := by exact_mod_cast this
          linarith⟩
      rcases this with ⟨u, hu, huval⟩
      obtain ⟨m, hm⟩ := hint u hu
      dsimp at huval; rw [hm] at huval
      have hm1 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      have hm2 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      omega
  have : θ₁ t - θ₂ t = 0 := (div_eq_zero_iff.mp hsub_eq).resolve_right hpi
  linarith

private lemma exists_angle_lift_Icc {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, g t ≠ 0)
    (θ₀ : ℝ) (h0 : unitExp θ₀ = g a / (‖g a‖ : ℂ)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc a b) ∧ θ a = θ₀ ∧
      ∀ t ∈ Set.Icc a b, unitExp (θ t) = g t / (‖g t‖ : ℂ) := by
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hnorm_cont : ContinuousOn (fun t => ‖g t‖) (Set.Icc a b) := continuous_norm.comp_continuousOn hg
  obtain ⟨tmin, htmin_mem, htmin⟩ := hcomp.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hnorm_cont
  set m := ‖g tmin‖ with hm_def
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne tmin htmin_mem)
  have huc : UniformContinuousOn g (Set.Icc a b) := hcomp.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc m hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : 0 < N := by
    by_contra h
    push_neg at h
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h
    rw [hN0] at hN
    simp at hN
    have : 0 ≤ (b - a) / δ := div_nonneg (sub_nonneg.mpr hab) hδ_pos.le
    linarith
  have hstep_le : (b - a) / N < δ := by
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNreal]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  let pt (k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / N)
  have hpt_mem : ∀ k ≤ N, pt k ∈ Set.Icc a b := by
    intro k hk
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hkreal : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    constructor
    · dsimp [pt]; nlinarith [div_nonneg (sub_nonneg.mpr hab) hNreal.le]
    · dsimp [pt]
      have : (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right hkreal (div_nonneg (sub_nonneg.mpr hab) hNreal.le)
      have heq : (N : ℝ) * ((b - a) / N) = b - a := mul_div_cancel₀ _ hNreal.ne'
      linarith
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by
    dsimp [pt]
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    rw [mul_div_cancel₀ _ hNreal]; ring
  have hind : ∀ k ≤ N, ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc a (pt k)) ∧ θ a = θ₀ ∧
      ∀ t ∈ Set.Icc a (pt k), unitExp (θ t) = g t / (‖g t‖ : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => θ₀, continuousOn_const, rfl, fun t ht => ?_⟩
      rw [hpt0] at ht
      have hta : t = a := le_antisymm ht.2 ht.1
      rw [hta, h0]
    | succ k ih =>
      intro hk
      obtain ⟨θ₁, hθ₁_cont, hθ₁_a, hθ₁_eq⟩ := ih (Nat.le_of_succ_le hk)
      have hpk_mem := hpt_mem k (Nat.le_of_succ_le hk)
      have hpk1_mem := hpt_mem (k + 1) hk
      have hpk_le : pt k ≤ pt (k + 1) := by
        dsimp [pt]; push_cast
        have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
        have : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) hNreal.le
        linarith
      let θ : ℝ → ℝ := fun t =>
        if t ≤ pt k then θ₁ t else θ₁ (pt k) + Complex.arg (g t / g (pt k))
      refine ⟨θ, ?_, ?_, ?_⟩
      · have hpiece2 : ContinuousOn (fun t => θ₁ (pt k) + Complex.arg (g t / g (pt k)))
            (Set.Icc (pt k) (pt (k + 1))) := by
          refine continuousOn_const.add ?_
          intro t ht
          have ht_ab : t ∈ Set.Icc a b := ⟨hpk_mem.1.trans ht.1, ht.2.trans hpk1_mem.2⟩
          have hdist : dist t (pt k) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have hdiff : pt (k + 1) - pt k = (b - a) / N := by dsimp [pt]; push_cast; ring
            linarith [ht.2, hdiff]
          have hnorm_lt : ‖g t - g (pt k)‖ < ‖g (pt k)‖ := by
            have := hδ t ht_ab (pt k) hpk_mem hdist
            rw [dist_eq_norm] at this
            exact lt_of_lt_of_le this (htmin hpk_mem)
          have hre : 0 < (g t / g (pt k)).re := re_div_pos_of_norm_sub_lt (hne (pt k) hpk_mem) hnorm_lt
          have hcat : ContinuousAt Complex.arg (g t / g (pt k)) :=
            Complex.continuousAt_arg (slitPlane_of_re_pos hre)
          have hdiv_cont : ContinuousWithinAt (fun u => g u / g (pt k)) (Set.Icc (pt k) (pt (k + 1))) t :=
            ((hg.mono (Set.Icc_subset_Icc hpk_mem.1 hpk1_mem.2)) t ht).div_const _
          exact ContinuousWithinAt.comp (f := fun u => g u / g (pt k)) hcat.continuousWithinAt hdiv_cont (Set.mapsTo_univ _ _)
        have hunion : ContinuousOn θ (Set.Icc a (pt k) ∪ Set.Icc (pt k) (pt (k + 1))) := by
          refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
          · exact hθ₁_cont.congr fun t ht => if_pos ht.2
          · refine hpiece2.congr fun t ht => ?_
            dsimp [θ]
            split_ifs with hle
            · have heq : t = pt k := le_antisymm hle ht.1
              rw [heq, div_self (hne (pt k) hpk_mem), Complex.arg_one, add_zero]
            · rfl
        rwa [Set.Icc_union_Icc_eq_Icc hpk_mem.1 hpk_le] at hunion
      · dsimp [θ]; rw [if_pos hpk_mem.1, hθ₁_a]
      · intro t ht
        dsimp [θ]
        split_ifs with hle
        · exact hθ₁_eq t ⟨ht.1, hle⟩
        · have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hpk1_mem.2⟩
          rw [unitExp_add, hθ₁_eq (pt k) ⟨hpk_mem.1, le_rfl⟩,
              norm_sub_eq_norm_div_norm (hne (pt k) hpk_mem) (hne t ht_ab)]
          have hw1 : g (pt k) ≠ 0 := hne (pt k) hpk_mem
          have hw2 : (‖g (pt k)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw1
          have ht2 : (‖g t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hne t ht_ab)
          field_simp [hw1, hw2, ht2]
  obtain ⟨θ, h1, h2, h3⟩ := hind N le_rfl
  rw [hptN] at h1 h3
  exact ⟨θ, h1, h2, h3⟩

private lemma angle_lift_diff_close {g₁ g₂ : ℝ → ℂ}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 1)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 1))
    (hne₁ : ∀ t ∈ Set.Icc 0 1, g₁ t ≠ 0) (hne₂ : ∀ t ∈ Set.Icc 0 1, g₂ t ≠ 0)
    (hclose : ∀ t ∈ Set.Icc 0 1, ‖g₂ t - g₁ t‖ < ‖g₁ t‖)
    {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁_cont : ContinuousOn θ₁ (Set.Icc 0 1)) (hθ₂_cont : ContinuousOn θ₂ (Set.Icc 0 1))
    (hθ₁_eq : ∀ t ∈ Set.Icc 0 1, unitExp (θ₁ t) = g₁ t / (‖g₁ t‖ : ℂ))
    (hθ₂_eq : ∀ t ∈ Set.Icc 0 1, unitExp (θ₂ t) = g₂ t / (‖g₂ t‖ : ℂ)) :
    θ₂ 1 - θ₁ 1 - Complex.arg (g₂ 1 / g₁ 1) = θ₂ 0 - θ₁ 0 - Complex.arg (g₂ 0 / g₁ 0) := by
  let ψ : ℝ → ℝ := fun t => θ₁ t + Complex.arg (g₂ t / g₁ t)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    refine hθ₁_cont.add ?_
    intro t ht
    have hre : 0 < (g₂ t / g₁ t).re := re_div_pos_of_norm_sub_lt (hne₁ t ht) (hclose t ht)
    have hcat : ContinuousAt Complex.arg (g₂ t / g₁ t) :=
      Complex.continuousAt_arg (slitPlane_of_re_pos hre)
    have hdiv : ContinuousWithinAt (fun u => g₂ u / g₁ u) (Set.Icc 0 1) t :=
      (hg₂ t ht).div (hg₁ t ht) (hne₁ t ht)
    exact ContinuousWithinAt.comp (f := fun u => g₂ u / g₁ u) hcat.continuousWithinAt hdiv (Set.mapsTo_univ _ _)
  let c := θ₂ 0 - ψ 0
  have hψc_cont : ContinuousOn (fun t => ψ t + c) (Set.Icc 0 1) := hψ_cont.add continuousOn_const
  have heq : ∀ t ∈ Set.Icc 0 1, unitExp (θ₂ t) = unitExp (ψ t + c) := by
    intro t ht
    have hψ_exp : ∀ u ∈ Set.Icc 0 1, unitExp (ψ u) = g₂ u / (‖g₂ u‖ : ℂ) := by
      intro u hu
      dsimp [ψ]
      rw [unitExp_add, hθ₁_eq u hu, norm_sub_eq_norm_div_norm (hne₁ u hu) (hne₂ u hu)]
      have hw1 : g₁ u ≠ 0 := hne₁ u hu
      have hw2 : (‖g₁ u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw1
      have hz2 : (‖g₂ u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hne₂ u hu)
      field_simp [hw1, hw2, hz2]
    have hc_exp : unitExp c = 1 := by
      dsimp [c]
      rw [unitExp_sub, hθ₂_eq 0 ⟨le_rfl, zero_le_one⟩, hψ_exp 0 ⟨le_rfl, zero_le_one⟩]
      exact div_self (div_ne_zero (hne₂ 0 ⟨le_rfl, zero_le_one⟩)
        (by exact_mod_cast norm_ne_zero_iff.mpr (hne₂ 0 ⟨le_rfl, zero_le_one⟩)))
    rw [unitExp_add, hc_exp, mul_one, hθ₂_eq t ht, hψ_exp t ht]
  have h1 := angle_lift_unique isPreconnected_Icc hθ₂_cont hψc_cont heq
    ⟨le_rfl, zero_le_one⟩ (by dsimp [c]; ring) 1 ⟨zero_le_one, le_rfl⟩
  dsimp [ψ, c] at h1
  linarith

private lemma angle_square_zero {Ψ : ℝ × ℝ → ℂ}
    (hΨ : ContinuousOn Ψ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hne : ∀ p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, Ψ p ≠ 0)
    {θ_b θ_r θ_l θ_t : ℝ → ℝ}
    (hb_c : ContinuousOn θ_b (Set.Icc 0 1))
    (hb_e : ∀ t ∈ Set.Icc 0 1, unitExp (θ_b t) = Ψ (0, t) / (‖Ψ (0, t)‖ : ℂ))
    (hr_c : ContinuousOn θ_r (Set.Icc 0 1))
    (hr_e : ∀ s ∈ Set.Icc 0 1, unitExp (θ_r s) = Ψ (s, 1) / (‖Ψ (s, 1)‖ : ℂ))
    (hl_c : ContinuousOn θ_l (Set.Icc 0 1))
    (hl_e : ∀ s ∈ Set.Icc 0 1, unitExp (θ_l s) = Ψ (s, 0) / (‖Ψ (s, 0)‖ : ℂ))
    (ht_c : ContinuousOn θ_t (Set.Icc 0 1))
    (ht_e : ∀ t ∈ Set.Icc 0 1, unitExp (θ_t t) = Ψ (1, t) / (‖Ψ (1, t)‖ : ℂ)) :
    (θ_b 1 - θ_b 0) + (θ_r 1 - θ_r 0) = (θ_l 1 - θ_l 0) + (θ_t 1 - θ_t 0) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hnorm_cont : ContinuousOn (fun p => ‖Ψ p‖) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_norm.comp_continuousOn hΨ
  obtain ⟨pmin, hpmin_mem, hpmin⟩ :=
    hcomp.exists_isMinOn ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ hnorm_cont
  set m := ‖Ψ pmin‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne pmin hpmin_mem)
  have huc : UniformContinuousOn Ψ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hΨ
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc m hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h; push_neg at h
    have : N = 0 := Nat.eq_zero_of_le_zero h
    rw [this] at hN; simp at hN; linarith [div_pos zero_lt_one hδ_pos]
  have hstep_lt : (1 : ℝ) / N < δ := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  have hclose_pair : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, |s₂ - s₁| ≤ 1 / N →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Ψ (s₂, t) - Ψ (s₁, t)‖ < ‖Ψ (s₁, t)‖ := by
    intro s₁ hs₁ s₂ hs₂ hds t ht
    have hdist : dist (s₂, t) (s₁, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      exact lt_of_le_of_lt hds hstep_lt
    have := hδ (s₂, t) ⟨hs₂, ht⟩ (s₁, t) ⟨hs₁, ht⟩ hdist
    rw [dist_eq_norm] at this
    exact lt_of_lt_of_le this (hpmin ⟨hs₁, ht⟩)
  have harg_eq_lift : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, ∀ (θ : ℝ → ℝ) (y : ℝ),
      y ∈ Set.Icc (0 : ℝ) 1 →
      s₁ ≤ s₂ → s₂ - s₁ ≤ 1 / N →
      ContinuousOn θ (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc 0 1, unitExp (θ s) = Ψ (s, y) / (‖Ψ (s, y)‖ : ℂ)) →
      Complex.arg (Ψ (s₂, y) / Ψ (s₁, y)) = θ s₂ - θ s₁ := by
    intro s₁ hs₁ s₂ hs₂ θ y hy hle hdiff hθc hθe
    let f : ℝ → ℝ := fun u => θ (s₁ + u * (s₂ - s₁)) - θ s₁
    let g : ℝ → ℝ := fun u => Complex.arg (Ψ (s₁ + u * (s₂ - s₁), y) / Ψ (s₁, y))
    have hlin_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, s₁ + u * (s₂ - s₁) ∈ Set.Icc (0 : ℝ) 1 := by
      intro u hu; constructor <;> nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hu.1, hu.2]
    have hlin_dist : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(s₁ + u * (s₂ - s₁)) - s₁| ≤ 1 / N := by
      intro u hu
      have : (s₁ + u * (s₂ - s₁)) - s₁ = u * (s₂ - s₁) := by ring
      rw [this, abs_of_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hle))]
      nlinarith [hu.2, hdiff]
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      refine (hθc.comp ?_ hlin_mem).sub continuousOn_const
      exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      intro u hu
      have hmu := hlin_mem u hu
      have hcl := hclose_pair s₁ hs₁ (s₁ + u * (s₂ - s₁)) hmu (hlin_dist u hu) y hy
      have hre := re_div_pos_of_norm_sub_lt (hne (s₁, y) ⟨hs₁, hy⟩) hcl
      have hcat := Complex.continuousAt_arg (slitPlane_of_re_pos hre)
      have hdiv : ContinuousWithinAt (fun v => Ψ (s₁ + v * (s₂ - s₁), y) / Ψ (s₁, y))
          (Set.Icc 0 1) u := by
        have hcomp_cont : ContinuousWithinAt (fun v => Ψ (s₁ + v * (s₂ - s₁), y))
            (Set.Icc 0 1) u := by
          refine ContinuousWithinAt.comp (f := fun v => (s₁ + v * (s₂ - s₁), y))
            (hΨ (s₁ + u * (s₂ - s₁), y) ⟨hmu, hy⟩) ?_ ?_
          · exact (continuousWithinAt_const.add (continuousWithinAt_id.mul continuousWithinAt_const)).prodMk
              continuousWithinAt_const
          · intro v hv; exact ⟨hlin_mem v hv, hy⟩
        exact hcomp_cont.div_const _
      exact ContinuousWithinAt.comp (f := fun v => Ψ (s₁ + v * (s₂ - s₁), y) / Ψ (s₁, y))
        hcat.continuousWithinAt hdiv (Set.mapsTo_univ _ _)
    have hfg : ∀ u ∈ Set.Icc (0 : ℝ) 1, unitExp (f u) = unitExp (g u) := by
      intro u hu
      have hmu := hlin_mem u hu
      dsimp [f, g]
      rw [unitExp_sub, hθe _ hmu, hθe s₁ hs₁,
          norm_sub_eq_norm_div_norm (hne (s₁, y) ⟨hs₁, hy⟩) (hne _ ⟨hmu, hy⟩)]
    have h0 : f 0 = g 0 := by
      dsimp [f, g]
      simp [div_self (hne (s₁, y) ⟨hs₁, hy⟩)]
    have h1 := angle_lift_unique isPreconnected_Icc hf_cont hg_cont hfg
      ⟨le_rfl, zero_le_one⟩ h0 1 ⟨zero_le_one, le_rfl⟩
    dsimp [f, g] at h1
    rw [show s₁ + 1 * (s₂ - s₁) = s₂ by ring] at h1
    exact h1.symm
  have hind : ∀ k ≤ N,
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, unitExp (θ t) = Ψ ((k : ℝ) / N, t) / (‖Ψ ((k : ℝ) / N, t)‖ : ℂ)) ∧
        (θ_b 1 - θ_b 0) + (θ_r ((k : ℝ) / N) - θ_r 0) =
          (θ_l ((k : ℝ) / N) - θ_l 0) + (θ 1 - θ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨θ_b, hb_c, ?_, ?_⟩
      · intro t ht; simpa using hb_e t ht
      · simp
    | succ k ih =>
      intro hk
      obtain ⟨θ₁, hθ₁_c, hθ₁_e, hθ₁_id⟩ := ih (Nat.le_of_succ_le hk)
      set s₁ : ℝ := (k : ℝ) / N
      set s₂ : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · exact (div_le_one hNr).mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hk))
      have hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · exact (div_le_one hNr).mpr (Nat.cast_le.mpr hk)
      have hle : s₁ ≤ s₂ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hNr.le
      have hdiff : s₂ - s₁ ≤ 1 / N := by
        dsimp [s₁, s₂]; push_cast; rw [add_div, add_sub_cancel_left]
      have hg₁_c : ContinuousOn (fun t => Ψ (s₁, t)) (Set.Icc 0 1) :=
        hΨ.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs₁, ht⟩)
      have hg₂_c : ContinuousOn (fun t => Ψ (s₂, t)) (Set.Icc 0 1) :=
        hΨ.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs₂, ht⟩)
      obtain ⟨θ₂, hθ₂_c, _, hθ₂_e⟩ := exists_angle_lift_Icc zero_le_one hg₂_c
        (fun t ht => hne (s₂, t) ⟨hs₂, ht⟩)
        (θ₁ 0 + Complex.arg (Ψ (s₂, 0) / Ψ (s₁, 0)))
        (by
          rw [unitExp_add, hθ₁_e 0 ⟨le_rfl, zero_le_one⟩,
              norm_sub_eq_norm_div_norm (hne (s₁, 0) ⟨hs₁, ⟨le_rfl, zero_le_one⟩⟩)
                (hne (s₂, 0) ⟨hs₂, ⟨le_rfl, zero_le_one⟩⟩)]
          have hw1 : Ψ (s₁, 0) ≠ 0 := hne (s₁, 0) ⟨hs₁, ⟨le_rfl, zero_le_one⟩⟩
          have hw2 : (‖Ψ (s₁, 0)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw1
          have hz2 : (‖Ψ (s₂, 0)‖ : ℂ) ≠ 0 := by
            exact_mod_cast norm_ne_zero_iff.mpr (hne (s₂, 0) ⟨hs₂, ⟨le_rfl, zero_le_one⟩⟩)
          field_simp [hw1, hw2, hz2])
      have hcl_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Ψ (s₂, t) - Ψ (s₁, t)‖ < ‖Ψ (s₁, t)‖ :=
        hclose_pair s₁ hs₁ s₂ hs₂ (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hdiff)
      have hrel := angle_lift_diff_close hg₁_c hg₂_c
        (fun t ht => hne (s₁, t) ⟨hs₁, ht⟩) (fun t ht => hne (s₂, t) ⟨hs₂, ht⟩)
        hcl_t hθ₁_c hθ₂_c hθ₁_e hθ₂_e
      have ha0 := harg_eq_lift s₁ hs₁ s₂ hs₂ θ_l 0 ⟨le_rfl, zero_le_one⟩ hle hdiff hl_c hl_e
      have ha1 := harg_eq_lift s₁ hs₁ s₂ hs₂ θ_r 1 ⟨zero_le_one, le_rfl⟩ hle hdiff hr_c hr_e
      refine ⟨θ₂, hθ₂_c, hθ₂_e, ?_⟩
      linarith
  obtain ⟨θN, hθN_c, hθN_e, hθN_id⟩ := hind N le_rfl
  have hNN : ((N : ℝ) / N) = 1 := div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  rw [hNN] at hθN_e hθN_id
  have huniq : θN 1 - θN 0 = θ_t 1 - θ_t 0 := by
    let c := θN 0 - θ_t 0
    have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, unitExp (θN t) = unitExp (θ_t t + c) := by
      intro t ht
      have hc : unitExp c = 1 := by
        dsimp [c]; rw [unitExp_sub, hθN_e 0 ⟨le_rfl, zero_le_one⟩, ht_e 0 ⟨le_rfl, zero_le_one⟩]
        exact div_self (div_ne_zero (hne (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)
          (by exact_mod_cast norm_ne_zero_iff.mpr (hne (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)))
      rw [unitExp_add, hc, mul_one, hθN_e t ht, ht_e t ht]
    have h1 := angle_lift_unique isPreconnected_Icc hθN_c (ht_c.add continuousOn_const) heq
      ⟨le_rfl, zero_le_one⟩ (by dsimp [c]; ring) 1 ⟨zero_le_one, le_rfl⟩
    dsimp [c] at h1; linarith
  linarith

private lemma angle_in_Icc_of_sin_nonneg {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn θ (Set.Icc a b))
    (hsin : ∀ t ∈ Set.Icc a b, 0 ≤ Real.sin (θ t))
    (h0 : θ a ∈ Set.Icc 0 π) :
    ∀ t ∈ Set.Icc a b, θ t ∈ Set.Icc 0 π := by
  have hconn := isPreconnected_Icc.image θ hc
  intro t ht
  have hmem : θ t ∈ θ '' Set.Icc a b := ⟨t, ht, rfl⟩
  have h0mem : θ a ∈ θ '' Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩
  constructor
  · by_contra hlt; push Not at hlt
    by_cases hgt : θ t < -π / 2
    · have hmid : (-π / 2) ∈ θ '' Set.Icc a b :=
        hconn.Icc_subset hmem h0mem ⟨by linarith, by linarith [h0.1, Real.pi_pos]⟩
      rcases hmid with ⟨u, hu, huv⟩
      have hsu := hsin u hu; rw [huv] at hsu
      have hsval : Real.sin (-π / 2) = -1 := by
        rw [show -π / 2 = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
      linarith [hsu, hsval]
    · push Not at hgt
      have hneg : Real.sin (θ t) < 0 := by
        have hpos : 0 < Real.sin (-θ t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
      linarith [hsin t ht]
  · by_contra hgt; push Not at hgt
    by_cases hlt : 3 * π / 2 < θ t
    · have hmid : (3 * π / 2) ∈ θ '' Set.Icc a b :=
        hconn.Icc_subset h0mem hmem ⟨by linarith [h0.2, Real.pi_pos], by linarith⟩
      rcases hmid with ⟨u, hu, huv⟩
      have hsu := hsin u hu; rw [huv] at hsu
      have hsval : Real.sin (3 * π / 2) = -1 := by
        rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      linarith [hsu, hsval]
    · push Not at hlt
      have hneg : Real.sin (θ t) < 0 := by
        have : 0 < Real.sin (θ t - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        have hsin_eq : Real.sin (θ t - π) = -Real.sin (θ t) := by
          rw [show θ t - π = -(π - θ t) by ring, Real.sin_neg, Real.sin_pi_sub]
        linarith
      linarith [hsin t ht]

private lemma angle_in_Icc_of_sin_nonpos {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn θ (Set.Icc a b))
    (hsin : ∀ t ∈ Set.Icc a b, Real.sin (θ t) ≤ 0)
    (h0 : θ a ∈ Set.Icc π (2 * π)) :
    ∀ t ∈ Set.Icc a b, θ t ∈ Set.Icc π (2 * π) := by
  have h := angle_in_Icc_of_sin_nonneg (θ := fun t => θ t - π) hab (hc.sub continuousOn_const)
    (fun t ht => by
      change 0 ≤ Real.sin (θ t - π)
      rw [Real.sin_sub_pi]; linarith [hsin t ht])
    ⟨by change 0 ≤ θ a - π; linarith [h0.1], by change θ a - π ≤ π; linarith [h0.2]⟩
  intro t ht
  exact ⟨by have := (h t ht).1; change 0 ≤ θ t - π at this; linarith,
         by have := (h t ht).2; change θ t - π ≤ π at this; linarith⟩

private lemma angle_in_Icc_of_cos_nonneg {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn θ (Set.Icc a b))
    (hcos : ∀ t ∈ Set.Icc a b, 0 ≤ Real.cos (θ t))
    (h0 : θ a ∈ Set.Icc (-π / 2) (π / 2)) :
    ∀ t ∈ Set.Icc a b, θ t ∈ Set.Icc (-π / 2) (π / 2) := by
  have h := angle_in_Icc_of_sin_nonneg (θ := fun t => θ t + π / 2) hab (hc.add continuousOn_const)
    (fun t ht => by
      change 0 ≤ Real.sin (θ t + π / 2)
      rw [Real.sin_add_pi_div_two]; exact hcos t ht)
    ⟨by change 0 ≤ θ a + π / 2; linarith [h0.1], by change θ a + π / 2 ≤ π; linarith [h0.2]⟩
  intro t ht
  exact ⟨by have := (h t ht).1; change 0 ≤ θ t + π / 2 at this; linarith,
         by have := (h t ht).2; change θ t + π / 2 ≤ π at this; linarith⟩

private lemma angle_in_Icc_of_cos_nonpos {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn θ (Set.Icc a b))
    (hcos : ∀ t ∈ Set.Icc a b, Real.cos (θ t) ≤ 0)
    (h0 : θ a ∈ Set.Icc (π / 2) (3 * π / 2)) :
    ∀ t ∈ Set.Icc a b, θ t ∈ Set.Icc (π / 2) (3 * π / 2) := by
  have h := angle_in_Icc_of_sin_nonneg (θ := fun t => θ t - π / 2) hab (hc.sub continuousOn_const)
    (fun t ht => by
      change 0 ≤ Real.sin (θ t - π / 2)
      rw [Real.sin_sub_pi_div_two]; linarith [hcos t ht])
    ⟨by change 0 ≤ θ a - π / 2; linarith [h0.1], by change θ a - π / 2 ≤ π; linarith [h0.2]⟩
  intro t ht
  exact ⟨by have := (h t ht).1; change 0 ≤ θ t - π / 2 at this; linarith,
         by have := (h t ht).2; change θ t - π / 2 ≤ π at this; linarith⟩

private lemma angle_in_Icc_of_cos_nonneg_shift {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn θ (Set.Icc a b))
    (hcos : ∀ t ∈ Set.Icc a b, 0 ≤ Real.cos (θ t))
    (h0 : θ a ∈ Set.Icc (3 * π / 2) (5 * π / 2)) :
    ∀ t ∈ Set.Icc a b, θ t ∈ Set.Icc (3 * π / 2) (5 * π / 2) := by
  have h := angle_in_Icc_of_cos_nonneg (θ := fun t => θ t - 2 * π) hab (hc.sub continuousOn_const)
    (fun t ht => by
      change 0 ≤ Real.cos (θ t - 2 * π)
      rw [Real.cos_sub_two_pi]; exact hcos t ht)
    ⟨by change -π / 2 ≤ θ a - 2 * π; linarith [h0.1], by change θ a - 2 * π ≤ π / 2; linarith [h0.2]⟩
  intro t ht
  exact ⟨by have := (h t ht).1; change -π / 2 ≤ θ t - 2 * π at this; linarith,
         by have := (h t ht).2; change θ t - 2 * π ≤ π / 2 at this; linarith⟩

end AngleLift

section HopfUmlaufsatz

private lemma mvt_approx {C C' : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hC' : ContinuousOn C' (Set.Icc 0 L))
    (hderiv : ∀ t ∈ Set.Icc 0 L, HasDerivWithinAt C (C' t) (Set.Icc 0 L) t)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t, s ∈ Set.Icc 0 L → t ∈ Set.Icc 0 L → s < t →
      |s - s₀| < δ → |t - s₀| < δ →
      ‖(C t - C s) / ((t - s : ℝ) : ℂ) - C' s₀‖ ≤ ε := by
  have hca := hC' s₀ hs₀
  rw [Metric.continuousWithinAt_iff] at hca
  obtain ⟨δ, hδ_pos, hδ⟩ := hca ε hε
  refine ⟨δ, hδ_pos, fun s t hs ht hst hsd htd => ?_⟩
  let g : ℝ → ℂ := fun u => C u - (u : ℂ) * C' s₀
  have hsub : Set.Icc s t ⊆ Set.Icc 0 L := Set.Icc_subset_Icc hs.1 ht.2
  have hg_deriv : ∀ u ∈ Set.Icc s t, HasDerivWithinAt g (C' u - C' s₀) (Set.Icc s t) u := by
    intro u hu
    have h1 := (hderiv u (hsub hu)).mono hsub
    have h2 : HasDerivWithinAt (fun v : ℝ => (v : ℂ) * C' s₀) (C' s₀) (Set.Icc s t) u := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (C' s₀)).hasDerivWithinAt (s := Set.Icc s t)
      simpa using this
    exact h1.sub h2
  have hg_bound : ∀ u ∈ Set.Icc s t, ‖C' u - C' s₀‖ ≤ ε := by
    intro u hu
    have hud : dist u s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      rw [abs_lt] at hsd htd
      constructor <;> linarith [hu.1, hu.2]
    have := hδ (hsub hu) hud
    rw [dist_eq_norm] at this
    exact this.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bound (convex_Icc s t) ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hst)] at hmvt
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hts_ne : ((t - s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hts_pos.ne'
  have hrew : (C t - C s) / ((t - s : ℝ) : ℂ) - C' s₀ = (g t - g s) / ((t - s : ℝ) : ℂ) := by
    dsimp [g]
    have ht_sub : ((t - s : ℝ) : ℂ) = (t : ℂ) - (s : ℂ) := Complex.ofReal_sub t s
    rw [ht_sub] at hts_ne ⊢
    field_simp [hts_ne]; ring
  rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hts_pos]
  exact (div_le_iff₀ hts_pos).mpr hmvt

private lemma hopf_umlaufsatz {C C' : ℝ → ℂ}
    (hC' : ContinuousOn C' (Set.Icc 0 4))
    (hderiv : ∀ t ∈ Set.Icc 0 4, HasDerivWithinAt C (C' t) (Set.Icc 0 4) t)
    (hreg : ∀ t ∈ Set.Icc 0 4, C' t ≠ 0)
    (hclosed : C 0 = C 4) (hclosed' : C' 0 = C' 4)
    (hsimple : ∀ s t, s ∈ Set.Icc 0 4 → t ∈ Set.Icc 0 4 → s < t → C s = C t → s = 0 ∧ t = 4)
    (hmin : ∀ t ∈ Set.Icc 0 4, (C 0).im ≤ (C t).im)
    (hdir0 : (C' 0).im = 0 ∧ 0 < (C' 0).re)
    {θ : ℝ → ℝ} (hθ_c : ContinuousOn θ (Set.Icc 0 4))
    (hθ_e : ∀ t ∈ Set.Icc 0 4, unitExp (θ t) = C' t / (‖C' t‖ : ℂ)) :
    θ 4 - θ 0 = 2 * π := by
  have hC_cont : ContinuousOn C (Set.Icc 0 4) := fun t ht => (hderiv t ht).continuousWithinAt
  have hc0_unit : C' 0 / (‖C' 0‖ : ℂ) = 1 := by
    have hr : C' 0 = ((C' 0).re : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact hdir0.1
    have hn : ‖C' 0‖ = (C' 0).re := by
      conv_lhs => rw [hr]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdir0.2]
    rw [hn, ← hr, div_self (hreg 0 ⟨le_rfl, by norm_num⟩)]
  have hc4_unit : C' 4 / (‖C' 4‖ : ℂ) = 1 := by rw [← hclosed', hc0_unit]
  let Φ : ℝ × ℝ → ℂ := fun p =>
    if p.1 = p.2 then C' p.1 / (‖C' p.1‖ : ℂ)
    else if p.1 = 0 ∧ p.2 = 4 then -1
    else (C p.2 - C p.1) / (‖C p.2 - C p.1‖ : ℂ)
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 4 ∧ p.2 ∈ Set.Icc 0 4 ∧ p.1 ≤ p.2}
  have hΦ_ne : ∀ p ∈ T, Φ p ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
    dsimp [Φ]
    split_ifs with heq hcor
    · exact div_ne_zero (hreg s hs) (by exact_mod_cast norm_ne_zero_iff.mpr (hreg s hs))
    · norm_num
    · have hlt : s < t := lt_of_le_of_ne hst heq
      have hne : C t - C s ≠ 0 := by
        intro h0
        have := hsimple s t hs ht hlt (sub_eq_zero.mp h0).symm
        exact hcor this
      exact div_ne_zero hne (by exact_mod_cast norm_ne_zero_iff.mpr hne)
  have hnorm_div : ∀ (z : ℂ) (r : ℝ), 0 < r →
      (z / (r : ℂ)) / (‖z / (r : ℂ)‖ : ℂ) = z / (‖z‖ : ℂ) := by
    intro z r hr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_div]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_cases hz : z = 0
    · simp [hz]
    · field_simp [hr', norm_ne_zero_iff.mpr hz]
  have hΦ_cont : ContinuousOn Φ T := by
    rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀, hst₀⟩
    by_cases heq : s₀ = t₀
    · subst heq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hPhi0 : Φ (s₀, s₀) = C' s₀ / (‖C' s₀‖ : ℂ) := by simp [Φ]
      have hnd_cont : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) (C' s₀) :=
        continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
          (by exact_mod_cast norm_ne_zero_iff.mpr (hreg s₀ hs₀))
      rw [Metric.continuousAt_iff] at hnd_cont
      obtain ⟨η, hη_pos, hη⟩ := hnd_cont ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mvt_approx (by norm_num : (0 : ℝ) < 4) hC' hderiv hs₀ (half_pos hη_pos)
      have hc_at := hC' s₀ hs₀
      rw [Metric.continuousWithinAt_iff] at hc_at
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hc_at η hη_pos
      refine ⟨min δ₁ (min δ₂ 1), lt_min hδ₁_pos (lt_min hδ₂_pos zero_lt_one), ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hst⟩ hdist
      rw [Prod.dist_eq, max_lt_iff] at hdist
      have hs1 : |s - s₀| < δ₁ := by
        rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist.1 (min_le_left _ _)
      have ht1 : |t - s₀| < δ₁ := by
        rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist.2 (min_le_left _ _)
      have hs2 : dist s s₀ < δ₂ := lt_of_lt_of_le hdist.1 ((min_le_right _ _).trans (min_le_left _ _))
      have hnot04 : ¬ (s = 0 ∧ t = 4) := by
        rintro ⟨rfl, rfl⟩
        rw [Real.dist_eq] at hdist
        have h1 : |0 - s₀| < 1 := lt_of_lt_of_le hdist.1 ((min_le_right _ _).trans (min_le_right _ _))
        have h2 : |4 - s₀| < 1 := lt_of_lt_of_le hdist.2 ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_lt] at h1 h2; linarith
      rw [hPhi0]; dsimp [Φ]
      split_ifs with hs_eq
      · exact hη (hδ₂ hs hs2)
      · have hlt : s < t := lt_of_le_of_ne hst hs_eq
        rw [← hnorm_div (C t - C s) (t - s) (sub_pos.mpr hlt)]
        exact hη (by rw [dist_eq_norm]; exact lt_of_le_of_lt (hδ₁ s t hs ht hlt hs1 ht1) (half_lt_self hη_pos))
    · by_cases hcor : s₀ = 0 ∧ t₀ = 4
      · rcases hcor with ⟨rfl, rfl⟩
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hPhi0 : Φ (0, 4) = (-C' 0) / (‖-C' 0‖ : ℂ) := by
          have hval : Φ (0, 4) = -1 := by simp [Φ]
          rw [hval, norm_neg, neg_div, hc0_unit]
        have hnd_cont : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) (-C' 0) :=
          continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
            (by exact_mod_cast norm_ne_zero_iff.mpr (neg_ne_zero.mpr (hreg 0 ⟨le_rfl, by norm_num⟩)))
        rw [Metric.continuousAt_iff] at hnd_cont
        obtain ⟨η, hη_pos, hη⟩ := hnd_cont ε hε
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mvt_approx (by norm_num : (0 : ℝ) < 4) hC' hderiv
          ⟨le_rfl, by norm_num⟩ (half_pos hη_pos)
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := mvt_approx (by norm_num : (0 : ℝ) < 4) hC' hderiv
          ⟨by norm_num, le_rfl⟩ (half_pos hη_pos)
        refine ⟨min δ₁ (min δ₂ 1), lt_min hδ₁_pos (lt_min hδ₂_pos zero_lt_one), ?_⟩
        rintro ⟨s, t⟩ ⟨hs, ht, hst⟩ hdist
        rw [Prod.dist_eq, max_lt_iff] at hdist
        have hs1 : |s - 0| < δ₁ := by
          rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist.1 (min_le_left _ _)
        have ht2 : |t - 4| < δ₂ := by
          rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist.2 ((min_le_right _ _).trans (min_le_left _ _))
        have hne_st : s ≠ t := by
          intro h; subst h
          rw [Real.dist_eq] at hdist
          have h1 : |s - 0| < 1 := lt_of_lt_of_le hdist.1 ((min_le_right _ _).trans (min_le_right _ _))
          have h2 : |s - 4| < 1 := lt_of_lt_of_le hdist.2 ((min_le_right _ _).trans (min_le_right _ _))
          rw [abs_lt] at h1 h2; linarith
        rw [hPhi0]; dsimp [Φ]
        rw [if_neg hne_st]
        split_ifs with hcor'
        · rw [← hPhi0]; simp [Φ, hε]
        · set r : ℝ := s + (4 - t)
          have hr_pos : 0 < r := by
            have : s ≠ 0 ∨ t ≠ 4 := by tauto
            rcases this with hs0 | ht4
            · have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              dsimp [r]; linarith [ht.2]
            · have : t < 4 := lt_of_le_of_ne ht.2 ht4
              dsimp [r]; linarith [hs.1]
          rw [← hnorm_div (C t - C s) r hr_pos]
          refine hη ?_
          rw [dist_eq_norm]
          have hbd_s : ‖C s - C 0 - (s : ℂ) * C' 0‖ ≤ (η / 2) * s := by
            by_cases hs0 : s = 0
            · subst hs0; simp
            · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have h := hδ₁ 0 s ⟨le_rfl, by norm_num⟩ hs hpos (by simp [hδ₁_pos]) hs1
              have hrew : (C s - C 0) / ((s - 0 : ℝ) : ℂ) - C' 0 =
                  (C s - C 0 - (s : ℂ) * C' 0) / (s : ℂ) := by
                have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
                rw [sub_zero]; field_simp [hs']
              rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
              exact (div_le_iff₀ hpos).mp h
          have hbd_t : ‖C 4 - C t - ((4 - t : ℝ) : ℂ) * C' 0‖ ≤ (η / 2) * (4 - t) := by
            by_cases ht4 : t = 4
            · subst ht4; simp
            · have hpos : 0 < 4 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht4)
              have h := hδ₂ t 4 ht ⟨by norm_num, le_rfl⟩ (lt_of_le_of_ne ht.2 ht4) ht2 (by simp [hδ₂_pos])
              rw [← hclosed'] at h
              have hrew : (C 4 - C t) / ((4 - t : ℝ) : ℂ) - C' 0 =
                  (C 4 - C t - ((4 - t : ℝ) : ℂ) * C' 0) / ((4 - t : ℝ) : ℂ) := by
                have ht' : ((4 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
                field_simp [ht']
              rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
              exact (div_le_iff₀ hpos).mp h
          have hrew : (C t - C s) / (r : ℂ) - (-C' 0) =
              -((C s - C 0 - (s : ℂ) * C' 0) + (C 4 - C t - ((4 - t : ℝ) : ℂ) * C' 0)) / (r : ℂ) := by
            have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
            have hr_cast : (r : ℂ) = (s : ℂ) + ((4 - t : ℝ) : ℂ) := by
              dsimp [r]; exact Complex.ofReal_add s (4 - t)
            rw [hr_cast] at hr' ⊢
            rw [← hclosed]; field_simp [hr']; ring
          rw [hrew, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
          have htri := norm_add_le (C s - C 0 - (s : ℂ) * C' 0) (C 4 - C t - ((4 - t : ℝ) : ℂ) * C' 0)
          have hsum : ‖(C s - C 0 - (s : ℂ) * C' 0) + (C 4 - C t - ((4 - t : ℝ) : ℂ) * C' 0)‖ ≤
              (η / 2) * r := by
            dsimp [r]; linarith
          exact lt_of_le_of_lt ((div_le_iff₀ hr_pos).mpr hsum) (half_lt_self hη_pos)
      · have hlt₀ : s₀ < t₀ := lt_of_le_of_ne hst₀ heq
        have hne₀ : C t₀ - C s₀ ≠ 0 := by
          intro h0; exact hcor (hsimple s₀ t₀ hs₀ ht₀ hlt₀ (sub_eq_zero.mp h0).symm)
        have hsub_cont : ContinuousWithinAt (fun p : ℝ × ℝ => (C p.2 - C p.1) / (‖C p.2 - C p.1‖ : ℂ))
            T (s₀, t₀) := by
          have hdiff : ContinuousWithinAt (fun p : ℝ × ℝ => C p.2 - C p.1) T (s₀, t₀) :=
            ((hC_cont t₀ ht₀).comp continuousWithinAt_snd (fun p hp => hp.2.1)).sub
              ((hC_cont s₀ hs₀).comp continuousWithinAt_fst (fun p hp => hp.1))
          have hnorm_d : ContinuousWithinAt (fun p : ℝ × ℝ => (‖C p.2 - C p.1‖ : ℂ)) T (s₀, t₀) :=
            ContinuousWithinAt.comp (f := fun p : ℝ × ℝ => C p.2 - C p.1)
              (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).continuousWithinAt
              hdiff (Set.mapsTo_univ _ _)
          exact hdiff.div hnorm_d (by exact_mod_cast norm_ne_zero_iff.mpr hne₀)
        have hev : ∀ᶠ p in nhdsWithin (s₀, t₀) T, Φ p = (C p.2 - C p.1) / (‖C p.2 - C p.1‖ : ℂ) := by
          have hopen1 : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
          have hopen2 : IsOpen {p : ℝ × ℝ | ¬ (p.1 = 0 ∧ p.2 = 4)} :=
            (isClosed_eq continuous_fst continuous_const |>.inter
              (isClosed_eq continuous_snd continuous_const)).isOpen_compl
          have hmem : (s₀, t₀) ∈ {p : ℝ × ℝ | p.1 ≠ p.2} ∩ {p : ℝ × ℝ | ¬ (p.1 = 0 ∧ p.2 = 4)} :=
            ⟨heq, hcor⟩
          filter_upwards [nhdsWithin_le_nhds ((hopen1.inter hopen2).mem_nhds hmem)] with p hp
          dsimp [Φ]; rw [if_neg hp.1, if_neg hp.2]
        exact hsub_cont.congr_of_eventuallyEq hev (by dsimp [Φ]; rw [if_neg heq, if_neg hcor])
  let Ψ : ℝ × ℝ → ℂ := fun p => Φ (4 * p.1, 4 * max p.1 p.2)
  have hΨ_mem : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (4 * p.1, 4 * max p.1 p.2) ∈ T := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    refine ⟨⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩,
            ⟨by dsimp; linarith [hs.1, le_max_left s t], by dsimp; linarith [max_le hs.2 ht.2]⟩,
            by dsimp; linarith [le_max_left s t]⟩
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine hΦ_cont.comp ?_ hΨ_mem
    exact ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul (continuous_fst.max continuous_snd))).continuousOn
  have hΨ_ne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Ψ p ≠ 0 :=
    fun p hp => hΦ_ne _ (hΨ_mem p hp)
  -- Bottom edge (0, t)
  have hb_g : ContinuousOn (fun t => Ψ (0, t)) (Set.Icc 0 1) :=
    hΨ_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩)
  have hb_0 : unitExp 0 = Ψ (0, 0) / (‖Ψ (0, 0)‖ : ℂ) := by
    simp [Ψ, Φ, hc0_unit, unitExp_zero]
  obtain ⟨θ_b, hb_c, hb_init, hb_e⟩ := exists_angle_lift_Icc zero_le_one hb_g
    (fun t ht => hΨ_ne (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩) 0 hb_0
  have hb_sin : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sin (θ_b t) := by
    intro t ht
    have him : Real.sin (θ_b t) = (Ψ (0, t) / (‖Ψ (0, t)‖ : ℂ)).im := by
      have h := congr_arg Complex.im (hb_e t ht)
      rw [unitExp_eq_cos_sin] at h; exact h
    rw [him, Complex.div_ofReal_im]
    refine div_nonneg ?_ (norm_nonneg _)
    dsimp [Ψ, Φ]
    have hmax : max (0 : ℝ) t = t := max_eq_right ht.1
    rw [hmax, mul_zero]
    split_ifs with heq hcor
    · rw [hc0_unit]; simp
    · simp
    · rw [Complex.div_ofReal_im]
      exact div_nonneg (sub_nonneg.mpr (hmin (4 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        (norm_nonneg _)
  have hb_range := angle_in_Icc_of_sin_nonneg zero_le_one hb_c hb_sin
    ⟨by linarith [hb_init], by linarith [hb_init, Real.pi_pos]⟩
  have hb_1 : θ_b 1 = π := by
    have hmem := hb_range 1 ⟨zero_le_one, le_rfl⟩
    have hexp : unitExp (θ_b 1) = unitExp π := by
      rw [hb_e 1 ⟨zero_le_one, le_rfl⟩, unitExp_pi]
      simp [Ψ, Φ, show ¬ ((1 : ℝ) ≤ 0) by norm_num]
    obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
    have hk0 : k = 0 := by omega
    rw [hk0] at hk; simp at hk; linarith
  -- Right edge (s, 1)
  have hr_g : ContinuousOn (fun s => Ψ (s, 1)) (Set.Icc 0 1) :=
    hΨ_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, ⟨zero_le_one, le_rfl⟩⟩)
  have hr_0 : unitExp π = Ψ (0, 1) / (‖Ψ (0, 1)‖ : ℂ) := by
    rw [unitExp_pi]; simp [Ψ, Φ, show ¬ ((1 : ℝ) ≤ 0) by norm_num]
  obtain ⟨θ_r, hr_c, hr_init, hr_e⟩ := exists_angle_lift_Icc zero_le_one hr_g
    (fun s hs => hΨ_ne (s, 1) ⟨hs, ⟨zero_le_one, le_rfl⟩⟩) π hr_0
  have hr_sin : ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.sin (θ_r s) ≤ 0 := by
    intro s hs
    have him : Real.sin (θ_r s) = (Ψ (s, 1) / (‖Ψ (s, 1)‖ : ℂ)).im := by
      have h := congr_arg Complex.im (hr_e s hs)
      rw [unitExp_eq_cos_sin] at h; exact h
    rw [him, Complex.div_ofReal_im]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (norm_nonneg _)
    dsimp [Ψ, Φ]
    have hmax : max s (1 : ℝ) = 1 := max_eq_right hs.2
    rw [hmax, mul_one]
    split_ifs with heq hcor
    · rw [show 4 * s = 4 by linarith, hc4_unit]; simp
    · simp
    · rw [Complex.div_ofReal_im]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (norm_nonneg _)
      have hm := hmin (4 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [hclosed] at hm; exact sub_nonpos.mpr hm
  have hr_range := angle_in_Icc_of_sin_nonpos zero_le_one hr_c hr_sin
    ⟨by linarith [hr_init], by linarith [hr_init, Real.pi_pos]⟩
  have hr_1 : θ_r 1 = 2 * π := by
    have hmem := hr_range 1 ⟨zero_le_one, le_rfl⟩
    have hexp : unitExp (θ_r 1) = unitExp (2 * π) := by
      rw [hr_e 1 ⟨zero_le_one, le_rfl⟩, unitExp_two_pi]
      simp [Ψ, Φ, hc4_unit]
    obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
    have hk0 : k = 0 := by omega
    rw [hk0] at hk; simp at hk; linarith
  -- Left edge (s, 0): s ↦ θ (4 * s)
  let θ_l : ℝ → ℝ := fun s => θ (4 * s)
  have hl_c : ContinuousOn θ_l (Set.Icc 0 1) :=
    hθ_c.comp (continuousOn_const.mul continuousOn_id)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hl_e : ∀ s ∈ Set.Icc (0 : ℝ) 1, unitExp (θ_l s) = Ψ (s, 0) / (‖Ψ (s, 0)‖ : ℂ) := by
    intro s hs
    have hmax : max s (0 : ℝ) = s := max_eq_left hs.1
    dsimp [θ_l, Ψ, Φ]
    rw [hmax, if_pos rfl]
    have hunit : ‖C' (4 * s) / (‖C' (4 * s)‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr
        (hreg (4 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)),
        div_self (norm_ne_zero_iff.mpr (hreg (4 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩))]
    rw [hunit, Complex.ofReal_one, div_one]
    exact hθ_e (4 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- Top edge (1, t): constant
  let θ_t : ℝ → ℝ := fun _ => 0
  have ht_c : ContinuousOn θ_t (Set.Icc 0 1) := continuousOn_const
  have ht_e : ∀ t ∈ Set.Icc (0 : ℝ) 1, unitExp (θ_t t) = Ψ (1, t) / (‖Ψ (1, t)‖ : ℂ) := by
    intro t ht
    have hmax : max (1 : ℝ) t = 1 := max_eq_left ht.2
    simp [θ_t, Ψ, Φ, hmax, hc4_unit, unitExp_zero, ht.2]
  have hsq := angle_square_zero hΨ_cont hΨ_ne hb_c hb_e hr_c hr_e hl_c hl_e ht_c ht_e
  dsimp [θ_l, θ_t] at hsq
  norm_num at hsq
  linarith

end HopfUmlaufsatz

section ClosingArc

private def toC (p : Plane) : ℂ := ⟨p.1, p.2⟩

private lemma toC_add (p q : Plane) : toC (p + q) = toC p + toC q := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (p q : Plane) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (r : ℝ) (p : Plane) : toC (r • p) = (r : ℂ) * toC p := by
  apply Complex.ext <;> simp [toC]

private lemma toC_neg (p : Plane) : toC (-p) = -toC p := by
  apply Complex.ext <;> simp [toC]

private lemma toC_eq_zero_iff (p : Plane) : toC p = 0 ↔ p = 0 := by
  constructor
  · intro h; ext
    · simpa [toC] using congr_arg Complex.re h
    · simpa [toC] using congr_arg Complex.im h
  · intro h; subst h; apply Complex.ext <;> simp [toC]

private lemma continuous_toC : Continuous toC := by
  have : toC = fun p : Plane => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp [toC]
  rw [this]; fun_prop

private noncomputable def toCLM : Plane →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := toC_add
      map_smul' := fun r p => by simp [toC_smul, Complex.real_smul] }

private lemma deriv_toC_comp {γ : ℝ → Plane} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun u => toC (γ u)) (toC (deriv γ t)) t := by
  have h := toCLM.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  change HasDerivAt (toC ∘ γ) (toC (deriv γ t)) t
  simpa [toCLM] using h

private def x1 (a u : ℝ) : ℝ := -u + (2 - 3 * a) * u ^ 2 + (2 * a - 1) * u ^ 3
private def dx1 (a u : ℝ) : ℝ := -1 + 2 * (2 - 3 * a) * u + 3 * (2 * a - 1) * u ^ 2
private def y1 (u : ℝ) : ℝ := 1 + u ^ 2 * (1 - u)
private def dy1 (u : ℝ) : ℝ := 2 * u - 3 * u ^ 2

private lemma hasDerivAt_x1 (a u : ℝ) : HasDerivAt (x1 a) (dx1 a u) u := by
  unfold x1 dx1
  have h1 := (hasDerivAt_id u).neg
  have h2 := (hasDerivAt_pow 2 u).const_mul (2 - 3 * a)
  have h3 := (hasDerivAt_pow 3 u).const_mul (2 * a - 1)
  have h := (h1.add h2).add h3
  have hd : (-1 : ℝ) + (2 - 3 * a) * (↑2 * u ^ (2 - 1)) + (2 * a - 1) * (↑3 * u ^ (3 - 1)) =
      -1 + 2 * (2 - 3 * a) * u + 3 * (2 * a - 1) * u ^ 2 := by ring
  exact h.congr_deriv hd

private lemma hasDerivAt_y1 (u : ℝ) : HasDerivAt y1 (dy1 u) u := by
  unfold y1 dy1
  have h := ((hasDerivAt_pow 2 u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))).const_add 1
  have hd : (↑2 * u ^ (2 - 1)) * (1 - u) + u ^ 2 * (0 - 1) = 2 * u - 3 * u ^ 2 := by ring
  exact h.congr_deriv hd

private lemma dx1_factor (a u : ℝ) : dx1 a u = -(1 - u) * (1 + 3 * (2 * a - 1) * u) := by
  unfold dx1; ring

private lemma dx1_neg {a u : ℝ} (ha : 1 ≤ a) (hu0 : 0 ≤ u) (hu1 : u < 1) : dx1 a u < 0 := by
  rw [dx1_factor]
  have h1 : 0 < 1 - u := sub_pos.mpr hu1
  have h2 : 0 < 1 + 3 * (2 * a - 1) * u := by nlinarith
  nlinarith

private lemma dx1_nonpos {a u : ℝ} (ha : 1 ≤ a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : dx1 a u ≤ 0 := by
  rw [dx1_factor]
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h2 : 0 ≤ 1 + 3 * (2 * a - 1) * u := by nlinarith
  nlinarith

private lemma x1_strictAnti {a : ℝ} (ha : 1 ≤ a) : StrictAntiOn (x1 a) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · exact (by unfold x1; fun_prop : Continuous (x1 a)).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_x1 a u).deriv]
    exact dx1_neg ha hu.1.le hu.2

private def p1 (a u : ℝ) : ℂ := ⟨x1 a u, y1 u⟩
private def dp1 (a u : ℝ) : ℂ := ⟨dx1 a u, dy1 u⟩
private def p2 (a u : ℝ) : ℂ := ⟨-a, 1 - u⟩
private def dp2 : ℂ := ⟨0, -1⟩
private def p3 (a u : ℝ) : ℂ := ⟨x1 a (1 - u), 1 - y1 (1 - u)⟩
private def dp3 (a u : ℝ) : ℂ := ⟨-dx1 a (1 - u), dy1 (1 - u)⟩

private lemma hasDerivAt_p1 (a u : ℝ) : HasDerivAt (p1 a) (dp1 a u) u := by
  have heq : p1 a = fun v => (x1 a v : ℂ) + (y1 v : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [p1]
  have hd : dp1 a u = (dx1 a u : ℂ) + (dy1 u : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [dp1]
  rw [heq, hd]
  have hx := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_x1 a u)
  have hy := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_y1 u)).mul_const Complex.I
  exact (hx.add hy).congr_deriv (by simp [Complex.ofRealCLM])

private lemma hasDerivAt_p2 (a u : ℝ) : HasDerivAt (p2 a) dp2 u := by
  have heq : p2 a = fun v => ((-a : ℝ) : ℂ) + ((1 - v : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [p2]
  have hd : dp2 = (0 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [dp2]
  rw [heq, hd]
  have hsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
    ((hasDerivAt_id u).const_sub (1 : ℝ)).congr_deriv (by norm_num)
  exact (hasDerivAt_const u ((-a : ℝ) : ℂ)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hsub).mul_const Complex.I)

private lemma hasDerivAt_p3 (a u : ℝ) : HasDerivAt (p3 a) (dp3 a u) u := by
  have hsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
    ((hasDerivAt_id u).const_sub (1 : ℝ)).congr_deriv (by norm_num)
  have hx : HasDerivAt (fun v => x1 a (1 - v)) (-dx1 a (1 - u)) u :=
    ((hasDerivAt_x1 a (1 - u)).comp u hsub).congr_deriv (by ring)
  have hy : HasDerivAt (fun v => 1 - y1 (1 - v)) (dy1 (1 - u)) u := by
    have h1 : HasDerivAt (fun v => y1 (1 - v)) (-dy1 (1 - u)) u :=
      ((hasDerivAt_y1 (1 - u)).comp u hsub).congr_deriv (by ring)
    exact (h1.const_sub (1 : ℝ)).congr_deriv (by ring)
  have heq : p3 a = fun v => (x1 a (1 - v) : ℂ) + ((1 - y1 (1 - v) : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [p3]
  have hd : dp3 a u = ((-dx1 a (1 - u) : ℝ) : ℂ) + (dy1 (1 - u) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [dp3]
  rw [heq, hd]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hx).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hy).mul_const Complex.I)

private lemma hasDerivWithinAt_piecewise_Icc {f f' : ℝ → ℂ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hL : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hR : ∀ t ∈ Set.Icc b c, HasDerivWithinAt f (f' t) (Set.Icc b c) t) :
    ∀ t ∈ Set.Icc a c, HasDerivWithinAt f (f' t) (Set.Icc a c) t := by
  intro t ht
  by_cases htb : t ≤ b
  · by_cases heq : t = b
    · subst heq
      have h := (hL t ⟨hab, le_rfl⟩).union (hR t ⟨le_rfl, hbc⟩)
      rwa [Set.Icc_union_Icc_eq_Icc hab hbc] at h
    · have hlt : t < b := lt_of_le_of_ne htb heq
      refine (hL t ⟨ht.1, htb⟩).mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Set.Iio b) := isOpen_Iio
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt), self_mem_nhdsWithin] with u hu1 hu2
      exact ⟨hu2.1, hu1.le⟩
  · push_neg at htb
    refine (hR t ⟨htb.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    have hopen : IsOpen (Set.Ioi b) := isOpen_Ioi
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds htb), self_mem_nhdsWithin] with u hu1 hu2
    exact ⟨hu1.le, hu2.2⟩

private lemma closing_simple (x : Bridge (0, 0) 1 1) (a : ℝ) (ha_ge : 1 ≤ a)
    (hx_gt : ∀ t ∈ Set.Icc (0 : ℝ) 1, -a < (x.γ t).1)
    (C : ℝ → ℂ)
    (hC_eq1 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), C t = p3 a (t + 1 / 3))
    (hC_eq2 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (5 / 3), C t = toC (x.γ (t - 2 / 3)))
    (hC_eq3 : ∀ t ∈ Set.Icc (5 / 3 : ℝ) (8 / 3), C t = p1 a (t - 5 / 3))
    (hC_eq4 : ∀ t ∈ Set.Icc (8 / 3 : ℝ) (11 / 3), C t = p2 a (t - 8 / 3))
    (hC_eq5 : ∀ t ∈ Set.Icc (11 / 3 : ℝ) 4, C t = p3 a (t - 11 / 3)) :
    ∀ s t, s ∈ Set.Icc (0 : ℝ) 4 → t ∈ Set.Icc (0 : ℝ) 4 → s < t → C s = C t → s = 0 ∧ t = 4 := by
  have hx1_0 : x1 a 0 = 0 := by simp [x1]
  have hx1_1 : x1 a 1 = -a := by unfold x1; ring
  have hy1_0 : y1 0 = 1 := by simp [y1]
  have hy1_1 : y1 1 = 1 := by simp [y1]
  have hx1_gt : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < 1 → -a < x1 a u := by
    intro u hu hlt; rw [← hx1_1]; exact x1_strictAnti ha_ge hu ⟨zero_le_one, le_rfl⟩ hlt
  have him_p3_neg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < u → u < 1 → (p3 a u).im < 0 := by
    intro u _ hp hl; simp only [p3, y1]; nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  have him_p1_gt : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < u → u < 1 → 1 < (p1 a u).im := by
    intro u _ hp hl; simp only [p1, y1]; nlinarith [sq_pos_of_pos hp]
  have hre_p1_gt : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < 1 → -a < (p1 a u).re := fun u hu hl => hx1_gt u hu hl
  have hre_p3_gt : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < u → -a < (p3 a u).re := fun u hu hp =>
    hx1_gt (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
  have hjoint1_C : p3 a 1 = toC (x.γ 0) := by
    rw [x.start]; apply Complex.ext <;> simp [p3, hx1_0, hy1_0, toC]
  have hjoint2_C : toC (x.γ 1) = p1 a 0 := by
    rw [x.finish]; apply Complex.ext <;> simp [p1, hx1_0, hy1_0, toC]
  intro s t hs ht hst hEq
  have hre_eq := congr_arg Complex.re hEq
  have him_eq := congr_arg Complex.im hEq
  by_cases hs1 : s ≤ 2 / 3
  · rw [hC_eq1 s ⟨hs.1, hs1⟩] at hEq hre_eq him_eq
    by_cases ht1 : t ≤ 2 / 3
    · rw [hC_eq1 t ⟨ht.1, ht1⟩] at hre_eq
      have hinj := (x1_strictAnti ha_ge).injOn ⟨by linarith, by linarith [hs.1]⟩
        ⟨by linarith, by linarith [ht.1]⟩ hre_eq
      linarith
    · by_cases ht2 : t ≤ 5 / 3
      · rw [hC_eq2 t ⟨by linarith, ht2⟩] at hEq him_eq
        have hys := x.strip ⟨t - 2 / 3, by constructor <;> linarith⟩
        by_cases hs_end : s = 2 / 3
        · subst hs_end
          have hx0 : x.γ (t - 2 / 3) = x.γ 0 := by
            rw [show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num] at hEq
            have h1 := hjoint1_C.symm.trans hEq
            exact Prod.ext (congr_arg Complex.re h1).symm (congr_arg Complex.im h1).symm
          have hinj := x.simple (show t - 2 / 3 ∈ I by constructor <;> linarith)
            (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩) hx0
          linarith
        · have hs_lt : s + 1 / 3 < 1 := by linarith [lt_of_le_of_ne hs1 hs_end]
          have hneg : (p3 a (s + 1 / 3)).im < 0 :=
            him_p3_neg _ ⟨by linarith [hs.1], by linarith⟩ (by linarith [hs.1]) hs_lt
          simp only [toC] at him_eq; linarith [hys.1]
      · by_cases ht3 : t ≤ 8 / 3
        · rw [hC_eq3 t ⟨by linarith, ht3⟩] at him_eq
          have h1 : (p3 a (s + 1 / 3)).im ≤ 0 := by
            simp only [p3, y1]; nlinarith [sq_nonneg (1 - (s + 1 / 3)), hs.1, hs1]
          have h2 : 1 ≤ (p1 a (t - 5 / 3)).im := by
            simp only [p1, y1]; nlinarith [sq_nonneg (t - 5 / 3), ht2, ht3]
          linarith
        · by_cases ht4 : t ≤ 11 / 3
          · rw [hC_eq4 t ⟨by linarith, ht4⟩] at hre_eq him_eq
            have h1 := hre_p3_gt (s + 1 / 3) ⟨by linarith [hs.1], by linarith⟩ (by linarith [hs.1])
            simp only [p2] at hre_eq; linarith
          · rw [hC_eq5 t ⟨by linarith, ht.2⟩] at hre_eq
            have hinj := (x1_strictAnti ha_ge).injOn
              ⟨by linarith, by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith⟩ hre_eq
            exact ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩
  · by_cases hs2 : s ≤ 5 / 3
    · rw [hC_eq2 s ⟨by linarith, hs2⟩] at hEq hre_eq him_eq
      have hys := x.strip ⟨s - 2 / 3, by constructor <;> linarith⟩
      have hxs := hx_gt (s - 2 / 3) ⟨by linarith, by linarith⟩
      by_cases ht2 : t ≤ 5 / 3
      · rw [hC_eq2 t ⟨by linarith, ht2⟩] at hEq
        have hx_eq : x.γ (s - 2 / 3) = x.γ (t - 2 / 3) :=
          Prod.ext (congr_arg Complex.re hEq) (congr_arg Complex.im hEq)
        have hinj := x.simple (show s - 2 / 3 ∈ I by constructor <;> linarith)
          (show t - 2 / 3 ∈ I by constructor <;> linarith) hx_eq
        linarith
      · by_cases ht3 : t ≤ 8 / 3
        · rw [hC_eq3 t ⟨by linarith, ht3⟩] at hEq hre_eq him_eq
          by_cases ht_start : t = 5 / 3
          · subst ht_start
            have hx1 : x.γ (s - 2 / 3) = x.γ 1 := by
              rw [sub_self] at hEq
              have h1 := hEq.trans hjoint2_C.symm
              exact Prod.ext (congr_arg Complex.re h1) (congr_arg Complex.im h1)
            have hinj := x.simple (show s - 2 / 3 ∈ I by constructor <;> linarith)
              (show (1 : ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩) hx1
            linarith
          · by_cases ht_end : t = 8 / 3
            · subst ht_end
              simp only [p1, show (8 / 3 : ℝ) - 5 / 3 = 1 by norm_num, hx1_1, toC] at hre_eq
              linarith
            · have h1 := him_p1_gt (t - 5 / 3) ⟨by linarith, by linarith⟩
                (by linarith [lt_of_le_of_ne (by linarith : 5 / 3 ≤ t) (Ne.symm ht_start)])
                (by linarith [lt_of_le_of_ne ht3 ht_end])
              simp only [toC] at him_eq; linarith [hys.2]
        · by_cases ht4 : t ≤ 11 / 3
          · rw [hC_eq4 t ⟨by linarith, ht4⟩] at hre_eq him_eq
            simp only [p2, toC] at hre_eq; linarith
          · rw [hC_eq5 t ⟨by linarith, ht.2⟩] at hre_eq him_eq
            by_cases ht_start : t = 11 / 3
            · subst ht_start
              simp only [p3, show (11 / 3 : ℝ) - 11 / 3 = 0 by norm_num, sub_zero, hx1_1, toC] at hre_eq
              linarith
            · have h1 := him_p3_neg (t - 11 / 3) ⟨by linarith, by linarith [ht.2]⟩
                (by linarith [lt_of_le_of_ne (by linarith : 11 / 3 ≤ t) (Ne.symm ht_start)])
                (by linarith [ht.2])
              simp only [toC] at him_eq; linarith [hys.1]
    · by_cases hs3 : s ≤ 8 / 3
      · rw [hC_eq3 s ⟨by linarith, hs3⟩] at hEq hre_eq him_eq
        by_cases ht3 : t ≤ 8 / 3
        · rw [hC_eq3 t ⟨by linarith, ht3⟩] at hre_eq
          have hinj := (x1_strictAnti ha_ge).injOn ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ hre_eq
          linarith
        · by_cases ht4 : t ≤ 11 / 3
          · rw [hC_eq4 t ⟨by linarith, ht4⟩] at hre_eq him_eq
            by_cases hs_end : s = 8 / 3
            · subst hs_end
              simp only [p1, p2, show (8 / 3 : ℝ) - 5 / 3 = 1 by norm_num, hy1_1] at him_eq
              linarith
            · have h1 := hre_p1_gt (s - 5 / 3) ⟨by linarith, by linarith⟩
                (by linarith [lt_of_le_of_ne hs3 hs_end])
              simp only [p2] at hre_eq; linarith
          · rw [hC_eq5 t ⟨by linarith, ht.2⟩] at him_eq
            have h1 : 1 ≤ (p1 a (s - 5 / 3)).im := by
              simp only [p1, y1]; nlinarith [sq_nonneg (s - 5 / 3), hs2, hs3]
            have h2 : (p3 a (t - 11 / 3)).im ≤ 0 := by
              simp only [p3, y1]; nlinarith [sq_nonneg (1 - (t - 11 / 3)), ht3, ht.2]
            linarith
      · by_cases hs4 : s ≤ 11 / 3
        · rw [hC_eq4 s ⟨by linarith, hs4⟩] at hEq hre_eq him_eq
          by_cases ht4 : t ≤ 11 / 3
          · rw [hC_eq4 t ⟨by linarith, ht4⟩] at him_eq
            simp only [p2] at him_eq; linarith
          · rw [hC_eq5 t ⟨by linarith, ht.2⟩] at hre_eq
            have h1 := hre_p3_gt (t - 11 / 3) ⟨by linarith, by linarith [ht.2]⟩ (by linarith)
            simp only [p2] at hre_eq; linarith
        · rw [hC_eq5 s ⟨by linarith, hs.2⟩, hC_eq5 t ⟨by linarith, ht.2⟩] at hre_eq
          have hinj := (x1_strictAnti ha_ge).injOn ⟨by linarith [hs.2], by linarith⟩
            ⟨by linarith [ht.2], by linarith⟩ hre_eq
          linarith

private lemma bridge_angle_track (x : Bridge (0, 0) 1 1) (a : ℝ) (ha_ge : 1 ≤ a)
    (C' : ℝ → ℂ)
    (hC'_eq1 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), C' t = dp3 a (t + 1 / 3))
    (hC'_eq2 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (5 / 3), C' t = toC (deriv x.γ (t - 2 / 3)))
    (hC'_eq3 : ∀ t ∈ Set.Icc (5 / 3 : ℝ) (8 / 3), C' t = dp1 a (t - 5 / 3))
    (hC'_eq4 : ∀ t ∈ Set.Icc (8 / 3 : ℝ) (11 / 3), C' t = dp2)
    (hC'_eq5 : ∀ t ∈ Set.Icc (11 / 3 : ℝ) 4, C' t = dp3 a (t - 11 / 3))
    (hclosed' : C' 0 = C' 4)
    (hC'0_unit : unitExp 0 = C' 0 / (‖C' 0‖ : ℂ))
    {θ : ℝ → ℝ} (hθ_c : ContinuousOn θ (Set.Icc 0 4)) (hθ_0 : θ 0 = 0)
    (hθ_e : ∀ t ∈ Set.Icc (0 : ℝ) 4, unitExp (θ t) = C' t / (‖C' t‖ : ℂ))
    (htotal : θ 4 = 2 * π) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = π ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, unitExp (ψ t) = toC (deriv x.γ t) / (‖toC (deriv x.γ t)‖ : ℂ) := by
  have hnorm_mk10 : ‖(⟨1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨1, 0⟩ : ℂ) = 1 by apply Complex.ext <;> simp, norm_one]
  have hnorm_mkN10 : ‖(⟨-1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨-1, 0⟩ : ℂ) = -1 by apply Complex.ext <;> simp, norm_neg, norm_one]
  have hnorm_dp2 : ‖dp2‖ = 1 := by
    rw [show dp2 = -Complex.I by apply Complex.ext <;> simp [dp2], norm_neg, Complex.norm_I]
  have hcos_eq : ∀ t ∈ Set.Icc (0 : ℝ) 4, Real.cos (θ t) = (C' t).re / ‖C' t‖ := by
    intro t ht
    have h := congr_arg Complex.re (hθ_e t ht)
    rw [unitExp_eq_cos_sin, Complex.div_ofReal_re] at h; exact h
  have hsin_eq : ∀ t ∈ Set.Icc (0 : ℝ) 4, Real.sin (θ t) = (C' t).im / ‖C' t‖ := by
    intro t ht
    have h := congr_arg Complex.im (hθ_e t ht)
    rw [unitExp_eq_cos_sin, Complex.div_ofReal_im] at h; exact h
  have hseg1 := angle_in_Icc_of_cos_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (hθ_c.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (fun t ht => by
      rw [hcos_eq t ⟨ht.1, by linarith [ht.2]⟩, hC'_eq1 t ht]
      have hdx := dx1_nonpos ha_ge (by linarith [ht.2] : 0 ≤ 1 - (t + 1 / 3))
        (by linarith [ht.1] : 1 - (t + 1 / 3) ≤ 1)
      exact div_nonneg (by simp only [dp3]; linarith) (norm_nonneg _))
    ⟨by linarith [hθ_0, Real.pi_pos], by linarith [hθ_0, Real.pi_pos]⟩
  have hθ_23 : θ (2 / 3) = 0 := by
    have hmem := hseg1 (2 / 3) ⟨by norm_num, le_rfl⟩
    have hexp : unitExp (θ (2 / 3)) = unitExp 0 := by
      rw [hθ_e (2 / 3) ⟨by norm_num, by norm_num⟩, hC'_eq2 (2 / 3) ⟨le_rfl, by norm_num⟩,
          sub_self, x.initial, unitExp_zero]
      simp only [toC, hnorm_mk10, Complex.ofReal_one, div_one]
      apply Complex.ext <;> simp
    obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
    have : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
      omega
    rw [this] at hk; simp at hk; exact hk
  have hexp_53 : unitExp (θ (5 / 3)) = unitExp π := by
    rw [hθ_e (5 / 3) ⟨by norm_num, by norm_num⟩, hC'_eq2 (5 / 3) ⟨by norm_num, le_rfl⟩,
        show (5 / 3 : ℝ) - 2 / 3 = 1 by norm_num, x.terminal, unitExp_pi]
    simp only [toC, hnorm_mkN10, Complex.ofReal_one, div_one]
    apply Complex.ext <;> simp
  obtain ⟨m, hm⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp_53
  have hθ_53 : θ (5 / 3) = π + m * (2 * π) := by linarith
  have hseg3 := angle_in_Icc_of_cos_nonpos (θ := fun t => θ t - m * (2 * π))
    (by norm_num : (5 / 3 : ℝ) ≤ 8 / 3)
    ((hθ_c.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).sub continuousOn_const)
    (fun t ht => by
      rw [Real.cos_sub_int_mul_two_pi, hcos_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hC'_eq3 t ht]
      have hdx := dx1_nonpos ha_ge (by linarith [ht.1] : 0 ≤ t - 5 / 3) (by linarith [ht.2] : t - 5 / 3 ≤ 1)
      exact div_nonpos_of_nonpos_of_nonneg (by simp only [dp1]; exact hdx) (norm_nonneg _))
    ⟨by linarith [hθ_53, Real.pi_pos], by linarith [hθ_53, Real.pi_pos]⟩
  have hθ_83 : θ (8 / 3) = θ (5 / 3) + π / 2 := by
    have hmem := hseg3 (8 / 3) ⟨by norm_num, le_rfl⟩
    have hsin : Real.sin (θ (8 / 3) - m * (2 * π)) = -1 := by
      rw [Real.sin_sub_int_mul_two_pi, hsin_eq (8 / 3) ⟨by norm_num, by norm_num⟩,
          hC'_eq4 (8 / 3) ⟨le_rfl, by norm_num⟩, hnorm_dp2]
      simp [dp2]
    have hexp : unitExp (θ (8 / 3) - m * (2 * π)) = unitExp (3 * π / 2) := by
      rw [unitExp_eq_cos_sin, unitExp_eq_cos_sin]
      have hcos : Real.cos (θ (8 / 3) - m * (2 * π)) = 0 := by
        rw [Real.cos_sub_int_mul_two_pi, hcos_eq (8 / 3) ⟨by norm_num, by norm_num⟩,
            hC'_eq4 (8 / 3) ⟨le_rfl, by norm_num⟩, hnorm_dp2]
        simp [dp2]
      have hsin' : Real.sin (3 * π / 2) = -1 := by
        rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      have hcos' : Real.cos (3 * π / 2) = 0 := by
        rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      apply Complex.ext <;> simp [hcos, hsin, hcos', hsin']
    obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
      omega
    rw [hk0] at hk; simp at hk; linarith
  have hθ_113 : θ (11 / 3) = θ (8 / 3) := by
    have hconst : ∀ t ∈ Set.Icc (8 / 3 : ℝ) (11 / 3), unitExp (θ t) = unitExp (θ (8 / 3)) := by
      intro t ht
      rw [hθ_e t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          hθ_e (8 / 3) ⟨by norm_num, by norm_num⟩,
          hC'_eq4 t ht, hC'_eq4 (8 / 3) ⟨le_rfl, by norm_num⟩]
    exact angle_lift_unique isPreconnected_Icc
      (hθ_c.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
      continuousOn_const hconst ⟨le_rfl, by norm_num⟩ rfl (11 / 3) ⟨by norm_num, le_rfl⟩
  have hseg5 := angle_in_Icc_of_cos_nonneg_shift (θ := fun t => θ t - m * (2 * π))
    (by norm_num : (11 / 3 : ℝ) ≤ 4)
    ((hθ_c.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).sub continuousOn_const)
    (fun t ht => by
      rw [Real.cos_sub_int_mul_two_pi, hcos_eq t ⟨by linarith [ht.1], ht.2⟩, hC'_eq5 t ht]
      have hdx := dx1_nonpos ha_ge (by linarith [ht.2] : 0 ≤ 1 - (t - 11 / 3))
        (by linarith [ht.1] : 1 - (t - 11 / 3) ≤ 1)
      exact div_nonneg (by simp only [dp3]; linarith) (norm_nonneg _))
    ⟨by linarith [hθ_113, hθ_83, hθ_53, Real.pi_pos],
     by linarith [hθ_113, hθ_83, hθ_53, Real.pi_pos]⟩
  have hθ_4_eq : θ 4 = θ (11 / 3) + π / 2 := by
    have hmem := hseg5 4 ⟨by norm_num, le_rfl⟩
    have hexp : unitExp (θ 4 - m * (2 * π)) = unitExp (2 * π) := by
      rw [unitExp_sub, show unitExp (m * (2 * π)) = 1 by
            exact (unitExp_eq_one_iff _).mpr ⟨m, rfl⟩,
          div_one, hθ_e 4 ⟨by norm_num, le_rfl⟩, ← hclosed', unitExp_two_pi,
          ← hC'0_unit, unitExp_zero]
    obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
      omega
    rw [hk0] at hk; simp at hk; linarith
  have hθ_53_eq_pi : θ (5 / 3) = π := by linarith
  refine ⟨fun u => θ (u + 2 / 3),
    hθ_c.comp (continuousOn_id.add continuousOn_const) (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩),
    by dsimp; rw [zero_add]; exact hθ_23,
    by dsimp; rw [show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num]; exact hθ_53_eq_pi,
    fun u hu => ?_⟩
  have h := hθ_e (u + 2 / 3) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [hC'_eq2 (u + 2 / 3) ⟨by linarith [hu.1], by linarith [hu.2]⟩] at h
  simpa using h

private lemma bridge_angle_pi (x : Bridge (0, 0) 1 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = π ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, unitExp (θ t) = toC (deriv x.γ t) / (‖toC (deriv x.γ t)‖ : ℂ) := by
  have hx_cont : ContinuousOn (fun t => (x.γ t).1) (Set.Icc 0 1) :=
    (continuous_fst.comp x.smooth.continuous).continuousOn
  obtain ⟨tmin, _, htmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hx_cont
  set a : ℝ := max 2 (1 - (x.γ tmin).1)
  have ha_ge : 1 ≤ a := by linarith [le_max_left (2 : ℝ) (1 - (x.γ tmin).1)]
  have hx_gt : ∀ t ∈ Set.Icc (0 : ℝ) 1, -a < (x.γ t).1 := by
    intro t ht
    have h1 : (x.γ tmin).1 ≤ (x.γ t).1 := htmin ht
    have h2 : 1 - (x.γ tmin).1 ≤ a := le_max_right _ _
    linarith
  have hx1_0 : x1 a 0 = 0 := by simp [x1]
  have hx1_1 : x1 a 1 = -a := by unfold x1; ring
  have hdx1_0 : dx1 a 0 = -1 := by simp [dx1]
  have hdx1_1 : dx1 a 1 = 0 := by unfold dx1; ring
  have hy1_0 : y1 0 = 1 := by simp [y1]
  have hy1_1 : y1 1 = 1 := by simp [y1]
  have hdy1_0 : dy1 0 = 0 := by simp [dy1]
  have hdy1_1 : dy1 1 = -1 := by unfold dy1; ring
  have hx1_gt : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < 1 → -a < x1 a u := by
    intro u hu hlt
    rw [← hx1_1]
    exact x1_strictAnti ha_ge hu ⟨zero_le_one, le_rfl⟩ hlt
  have hx1_lt : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < u → x1 a u < 0 := by
    intro u hu hpos
    rw [← hx1_0]
    exact x1_strictAnti ha_ge ⟨le_rfl, zero_le_one⟩ hu hpos
  let C : ℝ → ℂ := fun t =>
    if t ≤ 2 / 3 then p3 a (t + 1 / 3)
    else if t ≤ 5 / 3 then toC (x.γ (t - 2 / 3))
    else if t ≤ 8 / 3 then p1 a (t - 5 / 3)
    else if t ≤ 11 / 3 then p2 a (t - 8 / 3)
    else p3 a (t - 11 / 3)
  let C' : ℝ → ℂ := fun t =>
    if t ≤ 2 / 3 then dp3 a (t + 1 / 3)
    else if t ≤ 5 / 3 then toC (deriv x.γ (t - 2 / 3))
    else if t ≤ 8 / 3 then dp1 a (t - 5 / 3)
    else if t ≤ 11 / 3 then dp2
    else dp3 a (t - 11 / 3)
  have hjoint1_C : p3 a 1 = toC (x.γ 0) := by
    rw [x.start]; apply Complex.ext <;> simp [p3, hx1_0, hy1_0, toC]
  have hjoint1_C' : dp3 a 1 = toC (deriv x.γ 0) := by
    rw [x.initial]; apply Complex.ext <;> simp [dp3, hdx1_0, hdy1_0, toC]
  have hjoint2_C : toC (x.γ 1) = p1 a 0 := by
    rw [x.finish]; apply Complex.ext <;> simp [p1, hx1_0, hy1_0, toC]
  have hjoint2_C' : toC (deriv x.γ 1) = dp1 a 0 := by
    rw [x.terminal]; apply Complex.ext <;> simp [dp1, hdx1_0, hdy1_0, toC]
  have hjoint3_C : p1 a 1 = p2 a 0 := by
    apply Complex.ext <;> simp [p1, p2, hx1_1, hy1_1]
  have hjoint3_C' : dp1 a 1 = dp2 := by
    apply Complex.ext <;> simp [dp1, dp2, hdx1_1, hdy1_1]
  have hjoint4_C : p2 a 1 = p3 a 0 := by
    apply Complex.ext <;> simp [p2, p3, hx1_1, hy1_1]
  have hjoint4_C' : dp2 = dp3 a 0 := by
    apply Complex.ext <;> simp [dp2, dp3, hdx1_1, hdy1_1]
  have hdx_diff : ∀ u : ℝ, DifferentiableAt ℝ x.γ u :=
    fun u => (x.smooth.differentiable (by decide)).differentiableAt
  have hdx_cont : Continuous (fun u => toC (deriv x.γ u)) :=
    continuous_toC.comp (x.smooth.continuous_deriv (by decide))
  have hC_eq1 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), C t = p3 a (t + 1 / 3) := fun t ht => if_pos ht.2
  have hC_eq2 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (5 / 3), C t = toC (x.γ (t - 2 / 3)) := by
    intro t ht; dsimp [C]
    by_cases h1 : t = 2 / 3
    · rw [h1, if_pos le_rfl, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, sub_self]; exact hjoint1_C
    · rw [if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h1)]), if_pos ht.2]
  have hC_eq3 : ∀ t ∈ Set.Icc (5 / 3 : ℝ) (8 / 3), C t = p1 a (t - 5 / 3) := by
    intro t ht; dsimp [C]
    by_cases h2 : t = 5 / 3
    · rw [h2, if_neg (by norm_num), if_pos le_rfl, show (5 / 3 : ℝ) - 2 / 3 = 1 by norm_num, sub_self]; exact hjoint2_C
    · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h2)]), if_pos ht.2]
  have hC_eq4 : ∀ t ∈ Set.Icc (8 / 3 : ℝ) (11 / 3), C t = p2 a (t - 8 / 3) := by
    intro t ht; dsimp [C]
    by_cases h3 : t = 8 / 3
    · rw [h3, if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl,
          show (8 / 3 : ℝ) - 5 / 3 = 1 by norm_num, sub_self]; exact hjoint3_C
    · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]),
          if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h3)]), if_pos ht.2]
  have hC_eq5 : ∀ t ∈ Set.Icc (11 / 3 : ℝ) 4, C t = p3 a (t - 11 / 3) := by
    intro t ht; dsimp [C]
    by_cases h4 : t = 11 / 3
    · rw [h4, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl,
          show (11 / 3 : ℝ) - 8 / 3 = 1 by norm_num, sub_self]; exact hjoint4_C
    · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]),
          if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h4)])]
  have hC'_eq1 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), C' t = dp3 a (t + 1 / 3) := fun t ht => if_pos ht.2
  have hC'_eq2 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (5 / 3), C' t = toC (deriv x.γ (t - 2 / 3)) := by
    intro t ht; dsimp [C']
    by_cases h1 : t = 2 / 3
    · rw [h1, if_pos le_rfl, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, sub_self]; exact hjoint1_C'
    · rw [if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h1)]), if_pos ht.2]
  have hC'_eq3 : ∀ t ∈ Set.Icc (5 / 3 : ℝ) (8 / 3), C' t = dp1 a (t - 5 / 3) := by
    intro t ht; dsimp [C']
    by_cases h2 : t = 5 / 3
    · rw [h2, if_neg (by norm_num), if_pos le_rfl, show (5 / 3 : ℝ) - 2 / 3 = 1 by norm_num, sub_self]; exact hjoint2_C'
    · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h2)]), if_pos ht.2]
  have hC'_eq4 : ∀ t ∈ Set.Icc (8 / 3 : ℝ) (11 / 3), C' t = dp2 := by
    intro t ht; dsimp [C']
    by_cases h3 : t = 8 / 3
    · rw [h3, if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl,
          show (8 / 3 : ℝ) - 5 / 3 = 1 by norm_num]; exact hjoint3_C'
    · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]),
          if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h3)]), if_pos ht.2]
  have hC'_eq5 : ∀ t ∈ Set.Icc (11 / 3 : ℝ) 4, C' t = dp3 a (t - 11 / 3) := by
    intro t ht; dsimp [C']
    by_cases h4 : t = 11 / 3
    · rw [h4, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl,
          sub_self]; exact hjoint4_C'
    · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]),
          if_neg (by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm h4)])]
  have hC'_cont : ContinuousOn C' (Set.Icc 0 4) := by
    have hdp3_c : Continuous (dp3 a) := by
      have : dp3 a = fun u => ((-dx1 a (1 - u) : ℝ) : ℂ) + (dy1 (1 - u) : ℂ) * Complex.I := by
        funext u; apply Complex.ext <;> simp [dp3]
      rw [this]; unfold dx1 dy1; fun_prop
    have hdp1_c : Continuous (dp1 a) := by
      have : dp1 a = fun u => (dx1 a u : ℂ) + (dy1 u : ℂ) * Complex.I := by
        funext u; apply Complex.ext <;> simp [dp1]
      rw [this]; unfold dx1 dy1; fun_prop
    have h1 : ContinuousOn C' (Set.Icc 0 (2 / 3)) :=
      (hdp3_c.comp (continuous_id.add continuous_const)).continuousOn.congr hC'_eq1
    have h2 : ContinuousOn C' (Set.Icc (2 / 3) (5 / 3)) :=
      (hdx_cont.comp (continuous_id.sub continuous_const)).continuousOn.congr hC'_eq2
    have h3 : ContinuousOn C' (Set.Icc (5 / 3) (8 / 3)) :=
      (hdp1_c.comp (continuous_id.sub continuous_const)).continuousOn.congr hC'_eq3
    have h4 : ContinuousOn C' (Set.Icc (8 / 3) (11 / 3)) :=
      continuousOn_const.congr hC'_eq4
    have h5 : ContinuousOn C' (Set.Icc (11 / 3) 4) :=
      (hdp3_c.comp (continuous_id.sub continuous_const)).continuousOn.congr hC'_eq5
    have h12 : ContinuousOn C' (Set.Icc 0 (5 / 3)) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 5 / 3)]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have h13 : ContinuousOn C' (Set.Icc 0 (8 / 3)) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 5 / 3) (by norm_num : (5 / 3 : ℝ) ≤ 8 / 3)]
      exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
    have h14 : ContinuousOn C' (Set.Icc 0 (11 / 3)) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 8 / 3) (by norm_num : (8 / 3 : ℝ) ≤ 11 / 3)]
      exact h13.union_of_isClosed h4 isClosed_Icc isClosed_Icc
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 11 / 3) (by norm_num : (11 / 3 : ℝ) ≤ 4)]
    exact h14.union_of_isClosed h5 isClosed_Icc isClosed_Icc
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 4, HasDerivWithinAt C (C' t) (Set.Icc 0 4) t := by
    have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), HasDerivWithinAt C (C' t) (Set.Icc 0 (2 / 3)) t := by
      intro t ht
      have h0 : HasDerivAt (fun u => p3 a (u + 1 / 3)) (dp3 a (t + 1 / 3)) t :=
        (hasDerivAt_p3 a (t + 1 / 3)).comp_add_const t (1 / 3)
      rw [hC'_eq1 t ht]
      exact (h0.hasDerivWithinAt (s := Set.Icc 0 (2 / 3))).congr hC_eq1 (hC_eq1 t ht)
    have hd2 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (5 / 3), HasDerivWithinAt C (C' t) (Set.Icc (2 / 3) (5 / 3)) t := by
      intro t ht
      have h0 : HasDerivAt (fun u => toC (x.γ (u - 2 / 3))) (toC (deriv x.γ (t - 2 / 3))) t :=
        (deriv_toC_comp (hdx_diff (t - 2 / 3))).comp_sub_const t (2 / 3)
      rw [hC'_eq2 t ht]
      exact (h0.hasDerivWithinAt (s := Set.Icc (2 / 3) (5 / 3))).congr hC_eq2 (hC_eq2 t ht)
    have hd3 : ∀ t ∈ Set.Icc (5 / 3 : ℝ) (8 / 3), HasDerivWithinAt C (C' t) (Set.Icc (5 / 3) (8 / 3)) t := by
      intro t ht
      have h0 : HasDerivAt (fun u => p1 a (u - 5 / 3)) (dp1 a (t - 5 / 3)) t :=
        (hasDerivAt_p1 a (t - 5 / 3)).comp_sub_const t (5 / 3)
      rw [hC'_eq3 t ht]
      exact (h0.hasDerivWithinAt (s := Set.Icc (5 / 3) (8 / 3))).congr hC_eq3 (hC_eq3 t ht)
    have hd4 : ∀ t ∈ Set.Icc (8 / 3 : ℝ) (11 / 3), HasDerivWithinAt C (C' t) (Set.Icc (8 / 3) (11 / 3)) t := by
      intro t ht
      have h0 : HasDerivAt (fun u => p2 a (u - 8 / 3)) dp2 t :=
        (hasDerivAt_p2 a (t - 8 / 3)).comp_sub_const t (8 / 3)
      rw [hC'_eq4 t ht]
      exact (h0.hasDerivWithinAt (s := Set.Icc (8 / 3) (11 / 3))).congr hC_eq4 (hC_eq4 t ht)
    have hd5 : ∀ t ∈ Set.Icc (11 / 3 : ℝ) 4, HasDerivWithinAt C (C' t) (Set.Icc (11 / 3) 4) t := by
      intro t ht
      have h0 : HasDerivAt (fun u => p3 a (u - 11 / 3)) (dp3 a (t - 11 / 3)) t :=
        (hasDerivAt_p3 a (t - 11 / 3)).comp_sub_const t (11 / 3)
      rw [hC'_eq5 t ht]
      exact (h0.hasDerivWithinAt (s := Set.Icc (11 / 3) 4)).congr hC_eq5 (hC_eq5 t ht)
    have h12 := hasDerivWithinAt_piecewise_Icc (by norm_num) (by norm_num) hd1 hd2
    have h13 := hasDerivWithinAt_piecewise_Icc (by norm_num) (by norm_num) h12 hd3
    have h14 := hasDerivWithinAt_piecewise_Icc (by norm_num) (by norm_num) h13 hd4
    exact hasDerivWithinAt_piecewise_Icc (by norm_num) (by norm_num) h14 hd5
  have hdp1_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, dp1 a u ≠ 0 := by
    intro u hu h0
    by_cases hlt : u < 1
    · have := congr_arg Complex.re h0; simp [dp1] at this; linarith [dx1_neg ha_ge hu.1 hlt]
    · have heq : u = 1 := le_antisymm hu.2 (not_lt.mp hlt)
      subst heq; have := congr_arg Complex.im h0; simp [dp1, hdy1_1] at this
  have hdp3_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, dp3 a u ≠ 0 := by
    intro u hu h0
    by_cases hpos : 0 < u
    · have := congr_arg Complex.re h0; simp [dp3] at this
      linarith [dx1_neg ha_ge (by linarith [hu.2] : 0 ≤ 1 - u) (by linarith : 1 - u < 1)]
    · have heq : u = 0 := le_antisymm (not_lt.mp hpos) hu.1
      subst heq; have := congr_arg Complex.im h0; simp [dp3, hdy1_1] at this
  have hreg : ∀ t ∈ Set.Icc (0 : ℝ) 4, C' t ≠ 0 := by
    intro t ht
    by_cases h1 : t ≤ 2 / 3
    · rw [hC'_eq1 t ⟨ht.1, h1⟩]; exact hdp3_ne _ ⟨by linarith [ht.1], by linarith⟩
    · by_cases h2 : t ≤ 5 / 3
      · rw [hC'_eq2 t ⟨by linarith, h2⟩]
        exact fun h0 => x.regular ⟨t - 2 / 3, by constructor <;> linarith⟩ ((toC_eq_zero_iff _).mp h0)
      · by_cases h3 : t ≤ 8 / 3
        · rw [hC'_eq3 t ⟨by linarith, h3⟩]; exact hdp1_ne _ ⟨by linarith, by linarith⟩
        · by_cases h4 : t ≤ 11 / 3
          · rw [hC'_eq4 t ⟨by linarith, h4⟩]; intro h0; have := congr_arg Complex.im h0; simp [dp2] at this
          · rw [hC'_eq5 t ⟨by linarith, ht.2⟩]; exact hdp3_ne _ ⟨by linarith, by linarith [ht.2]⟩
  have hclosed : C 0 = C 4 := by
    rw [hC_eq1 0 ⟨le_rfl, by norm_num⟩, hC_eq5 4 ⟨by norm_num, le_rfl⟩]; norm_num
  have hclosed' : C' 0 = C' 4 := by
    rw [hC'_eq1 0 ⟨le_rfl, by norm_num⟩, hC'_eq5 4 ⟨by norm_num, le_rfl⟩]; norm_num
  have hdir0 : (C' 0).im = 0 ∧ 0 < (C' 0).re := by
    rw [hC'_eq1 0 ⟨le_rfl, by norm_num⟩]
    rw [show (0 : ℝ) + 1 / 3 = 1 / 3 by norm_num]
    constructor
    · simp [dp3, dy1]; norm_num
    · simp only [dp3]; exact neg_pos.mpr (dx1_neg ha_ge (by norm_num) (by norm_num))
  have hp3_min : ∀ u ∈ Set.Icc (0 : ℝ) 1, (p3 a (1 / 3)).im ≤ (p3 a u).im := by
    intro u hu
    simp only [p3, y1]
    have hfac : 1 - (1 + (1 - u) ^ 2 * (1 - (1 - u))) - (1 - (1 + (1 - 1 / 3) ^ 2 * (1 - (1 - 1 / 3)))) =
        (u - 1 / 3) ^ 2 * (4 / 3 - u) := by ring
    nlinarith [sq_nonneg (u - 1 / 3), hu.2]
  have hp3_min_neg : (p3 a (1 / 3)).im < 0 := by simp [p3, y1]; norm_num
  have hmin : ∀ t ∈ Set.Icc (0 : ℝ) 4, (C 0).im ≤ (C t).im := by
    intro t ht
    rw [hC_eq1 0 ⟨le_rfl, by norm_num⟩, show (0 : ℝ) + 1 / 3 = 1 / 3 by norm_num]
    by_cases h1 : t ≤ 2 / 3
    · rw [hC_eq1 t ⟨ht.1, h1⟩]; exact hp3_min _ ⟨by linarith [ht.1], by linarith⟩
    · by_cases h2 : t ≤ 5 / 3
      · rw [hC_eq2 t ⟨by linarith, h2⟩]
        have hs := (x.strip ⟨t - 2 / 3, by constructor <;> linarith⟩).1
        simp only [toC]; linarith
      · by_cases h3 : t ≤ 8 / 3
        · rw [hC_eq3 t ⟨by linarith, h3⟩]
          have : 1 ≤ (p1 a (t - 5 / 3)).im := by
            simp only [p1, y1]; nlinarith [sq_nonneg (t - 5 / 3), h2, h3]
          linarith
        · by_cases h4 : t ≤ 11 / 3
          · rw [hC_eq4 t ⟨by linarith, h4⟩]
            have : 0 ≤ (p2 a (t - 8 / 3)).im := by simp only [p2]; linarith
            linarith
          · rw [hC_eq5 t ⟨by linarith, ht.2⟩]; exact hp3_min _ ⟨by linarith, by linarith [ht.2]⟩
  have hsimple := closing_simple x a ha_ge hx_gt C hC_eq1 hC_eq2 hC_eq3 hC_eq4 hC_eq5
  have hC'0_unit : unitExp 0 = C' 0 / (‖C' 0‖ : ℂ) := by
    rw [unitExp_zero]
    have hr : C' 0 = ((C' 0).re : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact hdir0.1
    have hn : ‖C' 0‖ = (C' 0).re := by
      conv_lhs => rw [hr]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdir0.2]
    rw [hn, ← hr, div_self (hreg 0 ⟨le_rfl, by norm_num⟩)]
  obtain ⟨θ, hθ_c, hθ_0, hθ_e⟩ := exists_angle_lift_Icc (by norm_num : (0 : ℝ) ≤ 4) hC'_cont hreg 0 hC'0_unit
  have htotal : θ 4 = 2 * π := by
    have := hopf_umlaufsatz hC'_cont hderiv hreg hclosed hclosed' hsimple hmin hdir0 hθ_c hθ_e
    linarith
  exact bridge_angle_track x a ha_ge C' hC'_eq1 hC'_eq2 hC'_eq3 hC'_eq4 hC'_eq5 hclosed' hC'0_unit
    hθ_c hθ_0 hθ_e htotal

end ClosingArc

section MainAssembly

private abbrev NZ := {v : Plane // v ≠ 0}

private noncomputable def ofUnitExp (θ : ℝ) : NZ :=
  ⟨(Real.cos θ, Real.sin θ), fun h => by
    have h1 : Real.cos θ = 0 := congr_arg Prod.fst h
    have h2 : Real.sin θ = 0 := congr_arg Prod.snd h
    have := Real.cos_sq_add_sin_sq θ
    rw [h1, h2] at this; norm_num at this⟩


end MainAssembly

section BridgeAssemblyAndAngles

open Manifold

private lemma vec_eq_norm_smul_cos_sin {v : Plane} {θ : ℝ}
    (hv : v ≠ 0) (hθ : unitExp θ = toC v / (‖toC v‖ : ℂ)) :
    v = ‖toC v‖ • (Real.cos θ, Real.sin θ) := by
  have hr_pos : 0 < ‖toC v‖ := norm_pos_iff.mpr (mt (toC_eq_zero_iff _).mp hv)
  rw [unitExp_eq_cos_sin] at hθ
  have hne : (‖toC v‖ : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  have hmul := (eq_div_iff hne).mp hθ
  apply Prod.ext
  · have := congr_arg Complex.re hmul
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
    simpa [toC, mul_comm] using this.symm
  · have := congr_arg Complex.im hmul
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at this
    simpa [toC, mul_comm] using this.symm

private lemma homotopyRel_of_angle
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M)
    {γ₁ γ₂ : ℝ → Plane}
    (hγ₁ : ContinuousOn γ₁ I) (hγ₂ : ContinuousOn γ₂ I)
    (hreg₁ : ∀ t : I, deriv γ₁ t ≠ 0) (hreg₂ : ∀ t : I, deriv γ₂ t ≠ 0)
    (hstart : γ₁ 0 = γ₂ 0) (hfin : γ₁ 1 = γ₂ 1)
    {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁c : ContinuousOn θ₁ I) (hθ₂c : ContinuousOn θ₂ I)
    (hθ₁0 : θ₁ 0 = θ₂ 0) (hθ₁1 : θ₁ 1 = θ₂ 1)
    (hθ₁e : ∀ t : I, unitExp (θ₁ t.1) = toC (deriv γ₁ t.1) / (‖toC (deriv γ₁ t.1)‖ : ℂ))
    (hθ₂e : ∀ t : I, unitExp (θ₂ t.1) = toC (deriv γ₂ t.1) / (‖toC (deriv γ₂ t.1)‖ : ℂ)) :
    ∃ H : I × I → UM M, HomRel (cLift B.push γ₁) (cLift B.push γ₂) H := by
  let H : I × I → UM M := fun p =>
    B.push ((1 - p.1.1) • γ₁ p.2.1 + p.1.1 • γ₂ p.2.1)
      (ofUnitExp ((1 - p.1.1) * θ₁ p.2.1 + p.1.1 * θ₂ p.2.1)).1
  have hH_cont : Continuous H := by
    have hpos : Continuous (fun p : I × I => (1 - p.1.1) • γ₁ p.2.1 + p.1.1 • γ₂ p.2.1) := by
      have hc1 : Continuous (fun p : I × I => γ₁ p.2.1) :=
        hγ₁.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2)
      have hc2 : Continuous (fun p : I × I => γ₂ p.2.1) :=
        hγ₂.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc1).add
        ((continuous_subtype_val.comp continuous_fst).smul hc2)
    have hang : Continuous (fun p : I × I => (1 - p.1.1) * θ₁ p.2.1 + p.1.1 * θ₂ p.2.1) := by
      have ht1 : Continuous (fun p : I × I => θ₁ p.2.1) :=
        hθ₁c.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2)
      have ht2 : Continuous (fun p : I × I => θ₂ p.2.1) :=
        hθ₂c.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ht1).add
        ((continuous_subtype_val.comp continuous_fst).mul ht2)
    have hdir : Continuous (fun p : I × I => (ofUnitExp ((1 - p.1.1) * θ₁ p.2.1 + p.1.1 * θ₂ p.2.1)).1) :=
      (Real.continuous_cos.comp hang).prodMk (Real.continuous_sin.comp hang)
    exact B.continuous.comp_continuous (hpos.prodMk hdir) (fun p => (ofUnitExp _).2)
  have heq₁ : ∀ t : I, B.push (γ₁ t.1) (ofUnitExp (θ₁ t.1)).1 = cLift B.push γ₁ t := by
    intro t
    have hv := vec_eq_norm_smul_cos_sin (hreg₁ t) (hθ₁e t)
    have hr : 0 < ‖toC (deriv γ₁ t.1)‖ := norm_pos_iff.mpr (mt (toC_eq_zero_iff _).mp (hreg₁ t))
    calc B.push (γ₁ t.1) (ofUnitExp (θ₁ t.1)).1
        = B.push (γ₁ t.1) (‖toC (deriv γ₁ t.1)‖ • (ofUnitExp (θ₁ t.1)).1) :=
          (push_smul_pos B (ofUnitExp _).2 hr).symm
      _ = B.push (γ₁ t.1) (deriv γ₁ t.1) := by congr 1; exact hv.symm
  have heq₂ : ∀ t : I, B.push (γ₂ t.1) (ofUnitExp (θ₂ t.1)).1 = cLift B.push γ₂ t := by
    intro t
    have hv := vec_eq_norm_smul_cos_sin (hreg₂ t) (hθ₂e t)
    have hr : 0 < ‖toC (deriv γ₂ t.1)‖ := norm_pos_iff.mpr (mt (toC_eq_zero_iff _).mp (hreg₂ t))
    calc B.push (γ₂ t.1) (ofUnitExp (θ₂ t.1)).1
        = B.push (γ₂ t.1) (‖toC (deriv γ₂ t.1)‖ • (ofUnitExp (θ₂ t.1)).1) :=
          (push_smul_pos B (ofUnitExp _).2 hr).symm
      _ = B.push (γ₂ t.1) (deriv γ₂ t.1) := by congr 1; exact hv.symm
  refine ⟨H, hH_cont, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp [H]
    simpa using heq₁ t
  · intro t
    dsimp [H]
    simpa using heq₂ t
  · intro s
    dsimp [H]
    have hpos0 : (1 - s.1) • γ₁ 0 + s.1 • γ₂ 0 = γ₁ 0 := by
      rw [← hstart, ← add_smul]; simp
    have hang0 : (1 - s.1) * θ₁ 0 + s.1 * θ₂ 0 = θ₁ 0 := by
      rw [← hθ₁0]; ring
    have hgoal := heq₁ 0
    simpa [hpos0, hang0] using hgoal
  · intro s
    dsimp [H]
    have hpos1 : (1 - s.1) • γ₁ 1 + s.1 • γ₂ 1 = γ₁ 1 := by
      rw [← hfin, ← add_smul]; simp
    have hang1 : (1 - s.1) * θ₁ 1 + s.1 * θ₂ 1 = θ₁ 1 := by
      rw [← hθ₁1]; ring
    have hgoal := heq₁ 1
    simpa [hpos1, hang1] using hgoal

private lemma edge_eq_unitExp_of_angle_unit {v : I → NZ} (hv : Continuous v)
    (h0n : ‖toC (v 0).1‖ = 1) (h1n : ‖toC (v 1).1‖ = 1)
    {θ : ℝ → ℝ} (hθ_c : ContinuousOn θ (Set.Icc 0 1))
    (hθ_e : ∀ t : I, unitExp (θ t.1) = toC (v t).1 / (‖toC (v t).1‖ : ℂ))
    {α β : ℝ} (hα : θ 0 = α) (hβ : θ 1 = β) :
    edge v = edge (fun t : I => ofUnitExp ((1 - t.1) * α + t.1 * β)) := by
  have hr_pos : ∀ t : I, 0 < ‖toC (v t).1‖ := fun t =>
    norm_pos_iff.mpr (mt (toC_eq_zero_iff _).mp (v t).2)
  have hvt_eq : ∀ t : I, (v t).1 = ‖toC (v t).1‖ • (ofUnitExp (θ t.1)).1 :=
    fun t => vec_eq_norm_smul_cos_sin (v t).2 (hθ_e t)
  let H1 : I × I → NZ := fun p =>
    ⟨((1 - p.1.1) * ‖toC (v p.2).1‖ + p.1.1) • (ofUnitExp (θ p.2.1)).1, by
      apply smul_ne_zero
      · have hpos := hr_pos p.2
        have h0 := p.1.2.1
        have h1 := p.1.2.2
        have hge : 0 < (1 - p.1.1) * ‖toC (v p.2).1‖ + p.1.1 := by
          by_cases hp : p.1.1 = 1
          · rw [hp]; norm_num
          · have hlt : p.1.1 < 1 := lt_of_le_of_ne h1 hp
            have hmul : 0 < (1 - p.1.1) * ‖toC (v p.2).1‖ := mul_pos (sub_pos.mpr hlt) hpos
            linarith
        exact hge.ne'
      · exact (ofUnitExp (θ p.2.1)).2⟩
  have hH1_c : Continuous H1 := by
    have hscal : Continuous (fun p : I × I => (1 - p.1.1) * ‖toC (v p.2).1‖ + p.1.1) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_norm.comp (continuous_toC.comp (continuous_subtype_val.comp (hv.comp continuous_snd))))).add
        (continuous_subtype_val.comp continuous_fst)
    have hθ_sub : Continuous (fun p : I × I => θ p.2.1) :=
      hθ_c.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2)
    have hvec : Continuous (fun p : I × I => (ofUnitExp (θ p.2.1)).1) :=
      (Real.continuous_cos.comp hθ_sub).prodMk (Real.continuous_sin.comp hθ_sub)
    exact (hscal.smul hvec).subtype_mk _
  have heq1 : edge v = edge (fun t : I => ofUnitExp (θ t.1)) := by
    have h1 := edge_eq_of_homotopy_rel H1 hH1_c
      (p₀ := ofUnitExp α) (p₁ := ofUnitExp β)
      (fun s => by
        apply Subtype.ext; dsimp [H1]; rw [h0n, hα]
        change ((1 - s.1) * 1 + s.1) • (ofUnitExp α).1 = (ofUnitExp α).1
        rw [mul_one, sub_add_cancel, one_smul])
      (fun s => by
        apply Subtype.ext; dsimp [H1]; rw [h1n, hβ]
        change ((1 - s.1) * 1 + s.1) • (ofUnitExp β).1 = (ofUnitExp β).1
        rw [mul_one, sub_add_cancel, one_smul])
    have ht0' : (fun t : I => H1 (0, t)) = v := by
      funext t; apply Subtype.ext; dsimp [H1]
      rw [sub_zero, one_mul, add_zero]
      exact (hvt_eq t).symm
    have ht1 : (fun t : I => H1 (1, t)) = fun t : I => ofUnitExp (θ t.1) := by
      funext t; apply Subtype.ext; dsimp [H1]
      rw [sub_self, zero_mul, zero_add, one_smul]
    rwa [ht0', ht1] at h1
  let H2 : I × I → NZ := fun p =>
    ofUnitExp ((1 - p.1.1) * θ p.2.1 + p.1.1 * ((1 - p.2.1) * α + p.2.1 * β))
  have hH2_c : Continuous H2 := by
    have hθ_sub : Continuous (fun p : I × I => θ p.2.1) :=
      hθ_c.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2)
    have hang : Continuous (fun p : I × I =>
        (1 - p.1.1) * θ p.2.1 + p.1.1 * ((1 - p.2.1) * α + p.2.1 * β)) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hθ_sub).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_const).add
            ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))
    exact ((Real.continuous_cos.comp hang).prodMk (Real.continuous_sin.comp hang)).subtype_mk _
  have heq2 : edge (fun t : I => ofUnitExp (θ t.1)) =
      edge (fun t : I => ofUnitExp ((1 - t.1) * α + t.1 * β)) := by
    have h2 := edge_eq_of_homotopy_rel H2 hH2_c
      (p₀ := ofUnitExp α) (p₁ := ofUnitExp β)
      (fun s => by apply Subtype.ext; dsimp [H2, ofUnitExp]; congr 2 <;> simp [hα] <;> ring)
      (fun s => by apply Subtype.ext; dsimp [H2, ofUnitExp]; congr 2 <;> simp [hβ] <;> ring)
    have ht0 : (fun t : I => H2 (0, t)) = fun t : I => ofUnitExp (θ t.1) := by
      funext t; apply Subtype.ext; dsimp [H2, ofUnitExp]; simp
    have ht1 : (fun t : I => H2 (1, t)) = fun t : I => ofUnitExp ((1 - t.1) * α + t.1 * β) := by
      funext t; apply Subtype.ext; dsimp [H2, ofUnitExp]; simp
    rwa [ht0, ht1] at h2
  exact heq1.trans heq2

private lemma halfFiber_one_eq_semicircle :
    edge (fun t : I => (⟨segVec (1, 0) (0, 1) t, by
        intro h
        have h1 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) +
      edge (fun t : I => (⟨segVec (0, 1) (-1, 0) t, by
        intro h
        have h1 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) =
    edge (fun t : I => ofUnitExp ((1 - t.1) * 0 + t.1 * π)) := by
  let s1 : I → NZ := fun t => ⟨segVec (1, 0) (0, 1) t, by
    intro h
    have h1 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
    have h2 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
    linarith⟩
  let s2 : I → NZ := fun t => ⟨segVec (0, 1) (-1, 0) t, by
    intro h
    have h1 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
    have h2 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
    linarith⟩
  have hs1_c : Continuous s1 :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  have hs2_c : Continuous s2 :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  have hnorm_mk10 : ‖(⟨1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨1, 0⟩ : ℂ) = 1 by apply Complex.ext <;> simp, norm_one]
  have hnorm_mkN10 : ‖(⟨-1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨-1, 0⟩ : ℂ) = -1 by apply Complex.ext <;> simp, norm_neg, norm_one]
  have hnorm_mk01 : ‖(⟨0, 1⟩ : ℂ)‖ = 1 := by
    rw [show (⟨0, 1⟩ : ℂ) = Complex.I by apply Complex.ext <;> simp, Complex.norm_I]
  have hs1_ang : edge s1 = edge (fun t : I => ofUnitExp ((1 - t.1) * 0 + t.1 * (π / 2))) := by
    let g : ℝ → ℂ := fun t => ⟨1 - t, t⟩
    have hg_c : ContinuousOn g (Set.Icc 0 1) := by
      have : g = fun t => ((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        funext t; apply Complex.ext <;> simp [g]
      rw [this]; fun_prop
    have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
      intro t _ h0; have h1 := congr_arg Complex.re h0; have h2 := congr_arg Complex.im h0
      simp [g] at h1 h2; linarith
    obtain ⟨θ, hθc, hθ0, hθe⟩ := exists_angle_lift_Icc zero_le_one hg_c hg_ne 0
      (by simp only [g, sub_zero, unitExp_zero, hnorm_mk10, Complex.ofReal_one, div_one]
          apply Complex.ext <;> simp)
    have hsin : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sin (θ t) := fun t ht => by
      have h := congr_arg Complex.im (hθe t ht)
      rw [unitExp_eq_cos_sin, Complex.div_ofReal_im] at h
      dsimp at h; rw [h]; exact div_nonneg (by simp [g]; exact ht.1) (norm_nonneg _)
    have hr := angle_in_Icc_of_sin_nonneg zero_le_one hθc hsin
      ⟨by rw [hθ0], by rw [hθ0]; exact Real.pi_pos.le⟩
    have hθ1 : θ 1 = π / 2 := by
      have hmem := hr 1 ⟨zero_le_one, le_rfl⟩
      have hre : Real.cos (θ 1) = 0 := by
        have h := congr_arg Complex.re (hθe 1 ⟨zero_le_one, le_rfl⟩)
        rw [unitExp_eq_cos_sin, Complex.div_ofReal_re] at h; simpa [g] using h
      have hsn : Real.sin (θ 1) = 1 := by
        have h := congr_arg Complex.im (hθe 1 ⟨zero_le_one, le_rfl⟩)
        rw [unitExp_eq_cos_sin, Complex.div_ofReal_im] at h
        simpa [g, hnorm_mk01] using h
      have hexp : unitExp (θ 1) = unitExp (π / 2) := by
        rw [unitExp_eq_cos_sin, unitExp_eq_cos_sin]; apply Complex.ext <;> simp [hre, hsn]
      obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
        have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
        omega
      rw [hk0] at hk; simp at hk; linarith
    refine edge_eq_unitExp_of_angle_unit hs1_c
      (by simp [s1, segVec, toC, hnorm_mk10]) (by simp [s1, segVec, toC, hnorm_mk01]) hθc ?_ hθ0 hθ1
    intro t; simpa [s1, segVec, toC, g] using hθe t.1 t.2
  have hs2_ang : edge s2 = edge (fun t : I => ofUnitExp ((1 - t.1) * (π / 2) + t.1 * π)) := by
    let g : ℝ → ℂ := fun t => ⟨-t, 1 - t⟩
    have hg_c : ContinuousOn g (Set.Icc 0 1) := by
      have : g = fun t => ((-t : ℝ) : ℂ) + ((1 - t : ℝ) : ℂ) * Complex.I := by
        funext t; apply Complex.ext <;> simp [g]
      rw [this]; fun_prop
    have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
      intro t _ h0; have h1 := congr_arg Complex.re h0; have h2 := congr_arg Complex.im h0
      simp [g] at h1 h2; linarith
    obtain ⟨θ, hθc, hθ0, hθe⟩ := exists_angle_lift_Icc zero_le_one hg_c hg_ne (π / 2)
      (by rw [unitExp_eq_cos_sin]; simp only [g, neg_zero, sub_zero, hnorm_mk01, Complex.ofReal_one, div_one]
          apply Complex.ext <;> simp)
    have hsin : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sin (θ t) := fun t ht => by
      have h := congr_arg Complex.im (hθe t ht)
      rw [unitExp_eq_cos_sin, Complex.div_ofReal_im] at h
      dsimp at h; rw [h]; exact div_nonneg (by simp [g]; linarith [ht.2]) (norm_nonneg _)
    have hr := angle_in_Icc_of_sin_nonneg zero_le_one hθc hsin
      ⟨by rw [hθ0]; linarith [Real.pi_pos], by rw [hθ0]; linarith [Real.pi_pos]⟩
    have hθ1 : θ 1 = π := by
      have hmem := hr 1 ⟨zero_le_one, le_rfl⟩
      have hexp : unitExp (θ 1) = unitExp π := by
        rw [hθe 1 ⟨zero_le_one, le_rfl⟩, unitExp_pi]
        simp only [g, sub_self, hnorm_mkN10, Complex.ofReal_one, div_one]
        apply Complex.ext <;> simp
      obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hmem.1, Real.pi_pos] : (-1 : ℝ) < k)
        have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hmem.2, Real.pi_pos] : (k : ℝ) < 1)
        omega
      rw [hk0] at hk; simp at hk; linarith
    refine edge_eq_unitExp_of_angle_unit hs2_c
      (by simp [s2, segVec, toC, hnorm_mk01]) (by simp [s2, segVec, toC, hnorm_mkN10]) hθc ?_ hθ0 hθ1
    intro t; simpa [s2, segVec, toC, g] using hθe t.1 t.2
  rw [hs1_ang, hs2_ang]
  let a : I → NZ := fun t => ofUnitExp ((1 - t.1) * 0 + t.1 * (π / 2))
  let b : I → NZ := fun t => ofUnitExp ((1 - t.1) * (π / 2) + t.1 * π)
  have ha_c : Continuous a :=
    ((Real.continuous_cos.comp (by continuity)).prodMk (Real.continuous_sin.comp (by continuity))).subtype_mk _
  have hb_c : Continuous b :=
    ((Real.continuous_cos.comp (by continuity)).prodMk (Real.continuous_sin.comp (by continuity))).subtype_mk _
  have hab : a 1 = b 0 := by apply Subtype.ext; dsimp [a, b, ofUnitExp]; simp
  rw [← edge_concat a b ha_c hb_c hab]
  congr 1; funext t; apply Subtype.ext
  dsimp [a, b, ofUnitExp]
  split_ifs with h
  · apply Prod.ext <;> dsimp <;> congr 1 <;> ring
  · apply Prod.ext <;> dsimp <;> congr 1 <;> ring

private lemma seg10_ne (t : I) : segVec (1, 0) (0, 1) t ≠ 0 := by
  intro h
  have h1 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
  have h2 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
  linarith

private lemma seg01_ne (t : I) : segVec (0, 1) (-1, 0) t ≠ 0 := by
  intro h
  have h1 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
  have h2 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
  linarith

private lemma segN10_ne (t : I) : segVec (-1, 0) (0, -1) t ≠ 0 := by
  intro h
  have h1 : -(1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
  have h2 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
  linarith

private lemma seg0N1_ne (t : I) : segVec (0, -1) (1, 0) t ≠ 0 := by
  intro h
  have h1 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
  have h2 : -(1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
  linarith

private lemma halfFiber_neg_one_eq_semicircle :
    edge (fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ)) +
      edge (fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ)) =
    edge (fun t : I => ofUnitExp (π + t.1 * π)) := by
  let negNZ : NZ → NZ := fun v => ⟨-v.1, neg_ne_zero.mpr v.2⟩
  have hneg_c : Continuous negNZ := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  have h := congr_arg (mapModB negNZ hneg_c) halfFiber_one_eq_semicircle
  simp only [map_add, mapModB_edge] at h
  have hr1 : (negNZ ∘ fun t : I => (⟨segVec (1, 0) (0, 1) t, seg10_ne t⟩ : NZ)) =
      fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ) := by
    ext t <;> simp [negNZ, segVec]
  have hr2 : (negNZ ∘ fun t : I => (⟨segVec (0, 1) (-1, 0) t, seg01_ne t⟩ : NZ)) =
      fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ) := by
    ext t <;> simp [negNZ, segVec]
  have hsemi : (negNZ ∘ fun t : I => ofUnitExp ((1 - t.1) * 0 + t.1 * π)) =
      fun t : I => ofUnitExp (π + t.1 * π) := by
    funext t; apply Subtype.ext
    dsimp [negNZ, ofUnitExp]
    rw [add_comm π (t.1 * π)]
    apply Prod.ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  rwa [hr1, hr2, hsemi] at h

private lemma rotBridge_hasDerivAt (y : Bridge (1, 1) (-1) (-1)) (t : ℝ) :
    HasDerivAt (fun u => (1, 1) - y.γ u) (-deriv y.γ t) t := by
  exact (((y.smooth.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt.const_sub
    ((1 : ℝ), (1 : ℝ))).congr_deriv (by simp)

private def rotBridge (y : Bridge (1, 1) (-1) (-1)) : Bridge (0, 0) 1 1 where
  γ := fun t => (1, 1) - y.γ t
  smooth := contDiff_const.sub y.smooth
  simple := fun s hs t ht h => y.simple hs ht (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
    exact Prod.ext (by simp at h1; linarith) (by simp at h2; linarith))
  regular := fun t h0 => by
    rw [(rotBridge_hasDerivAt y t).deriv] at h0
    exact y.regular t (neg_eq_zero.mp h0)
  start := by rw [y.start]; ext <;> norm_num
  finish := by rw [y.finish]; ext <;> norm_num
  initial := by
    rw [(rotBridge_hasDerivAt y 0).deriv, y.initial]; ext <;> norm_num
  terminal := by
    rw [(rotBridge_hasDerivAt y 1).deriv, y.terminal]; ext <;> norm_num
  strip := fun t => by
    have hs := y.strip t
    constructor <;> simp at hs ⊢ <;> linarith

private lemma bridge_angle_neg (y : Bridge (1, 1) (-1) (-1)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ θ 0 = π ∧ θ 1 = 2 * π ∧
      ∀ t ∈ I, unitExp (θ t) = toC (deriv y.γ t) / (‖toC (deriv y.γ t)‖ : ℂ) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθe⟩ := bridge_angle_pi (rotBridge y)
  refine ⟨fun t => θ t + π, hθc.add continuousOn_const, by dsimp; rw [hθ0, zero_add],
    by dsimp; rw [hθ1]; ring, fun t ht => ?_⟩
  have h := hθe t ht
  dsimp [rotBridge] at h
  rw [(rotBridge_hasDerivAt y t).deriv, toC_neg, norm_neg, neg_div] at h
  rw [unitExp_add, unitExp_pi, mul_neg_one, h, neg_neg]

private lemma reflBridge_hasDerivAt (x : Bridge (0, 1) 1 (-1)) (t : ℝ) :
    HasDerivAt (fun u => ((x.γ u).1, 1 - (x.γ u).2)) ((deriv x.γ t).1, -(deriv x.γ t).2) t := by
  have h := ((x.smooth.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have h1 : HasDerivAt (fun u => (x.γ u).1) (deriv x.γ t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2' : HasDerivAt (fun u => (x.γ u).2) (deriv x.γ t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun u => 1 - (x.γ u).2) (-(deriv x.γ t).2) t :=
    h2'.const_sub 1
  exact h1.prodMk h2

private def reflBridge (x : Bridge (0, 1) 1 (-1)) : Bridge (0, 0) 1 1 where
  γ := fun t => ((x.γ t).1, 1 - (x.γ t).2)
  smooth := (contDiff_fst.comp x.smooth).prodMk (contDiff_const.sub (contDiff_snd.comp x.smooth))
  simple := fun s hs t ht h => x.simple hs ht (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
    exact Prod.ext (by simpa using h1) (by simp at h2; linarith))
  regular := fun t h0 => by
    rw [(reflBridge_hasDerivAt x t).deriv] at h0
    have h1 : (deriv x.γ t).1 = 0 := congr_arg Prod.fst h0
    have h2 : -(deriv x.γ t).2 = 0 := congr_arg Prod.snd h0
    exact x.regular t (Prod.ext h1 (neg_eq_zero.mp h2))
  start := by rw [x.start]; ext <;> norm_num
  finish := by rw [x.finish]; ext <;> norm_num
  initial := by
    rw [(reflBridge_hasDerivAt x 0).deriv, x.initial]; ext <;> norm_num
  terminal := by
    rw [(reflBridge_hasDerivAt x 1).deriv, x.terminal]; ext <;> norm_num
  strip := fun t => by
    have hs := x.strip t
    constructor <;> simp at hs ⊢ <;> linarith

private lemma bridge_angle_par_left (x : Bridge (0, 1) 1 (-1)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ θ 0 = 0 ∧ θ 1 = -π ∧
      ∀ t ∈ I, unitExp (θ t) = toC (deriv x.γ t) / (‖toC (deriv x.γ t)‖ : ℂ) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθe⟩ := bridge_angle_pi (reflBridge x)
  refine ⟨fun t => -θ t, hθc.neg, by dsimp; rw [hθ0, neg_zero], by dsimp; rw [hθ1], fun t ht => ?_⟩
  have h := hθe t ht
  dsimp [reflBridge] at h
  rw [(reflBridge_hasDerivAt x t).deriv] at h
  have hconj : toC ((deriv x.γ t).1, -(deriv x.γ t).2) = starRingEnd ℂ (toC (deriv x.γ t)) := by
    apply Complex.ext <;> simp [toC]
  rw [hconj, Complex.norm_conj] at h
  have hunit : unitExp (-θ t) = starRingEnd ℂ (unitExp (θ t)) := by
    rw [unitExp_eq_cos_sin, unitExp_eq_cos_sin]
    apply Complex.ext <;> simp
  rw [hunit, h, map_div₀, Complex.conj_ofReal, Complex.conj_conj]

private lemma bridge_edge_eq_halfFiber_one (x : Bridge (0, 0) 1 1) :
    edge (fun t : I => (⟨deriv x.γ t, x.regular t⟩ : NZ)) =
      edge (fun t : I => (⟨segVec (1, 0) (0, 1) t, by
        intro h
        have h1 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) +
      edge (fun t : I => (⟨segVec (0, 1) (-1, 0) t, by
        intro h
        have h1 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : (1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθe⟩ := bridge_angle_pi x
  rw [halfFiber_one_eq_semicircle]
  have hv_c : Continuous (fun t : I => (⟨deriv x.γ t, x.regular t⟩ : NZ)) :=
    ((x.smooth.continuous_deriv (by decide)).comp continuous_subtype_val).subtype_mk _
  have hnorm_mk10 : ‖(⟨1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨1, 0⟩ : ℂ) = 1 by apply Complex.ext <;> simp, norm_one]
  have hnorm_mkN10 : ‖(⟨-1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨-1, 0⟩ : ℂ) = -1 by apply Complex.ext <;> simp, norm_neg, norm_one]
  exact edge_eq_unitExp_of_angle_unit hv_c
    (by simp [x.initial, toC, hnorm_mk10]) (by simp [x.terminal, toC, hnorm_mkN10]) hθc
    (fun t => hθe t.1 t.2) hθ0 hθ1

private lemma bridge_edge_eq_halfFiber_neg_one (y : Bridge (1, 1) (-1) (-1)) :
    edge (fun t : I => (⟨deriv y.γ t, y.regular t⟩ : NZ)) =
      edge (fun t : I => (⟨segVec (-1, 0) (0, -1) t, by
        intro h
        have h1 : -(1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) +
      edge (fun t : I => (⟨segVec (0, -1) (1, 0) t, by
        intro h
        have h1 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : -(1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθe⟩ := bridge_angle_neg y
  rw [halfFiber_neg_one_eq_semicircle]
  have hv_c : Continuous (fun t : I => (⟨deriv y.γ t, y.regular t⟩ : NZ)) :=
    ((y.smooth.continuous_deriv (by decide)).comp continuous_subtype_val).subtype_mk _
  have hnorm_mk10 : ‖(⟨1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨1, 0⟩ : ℂ) = 1 by apply Complex.ext <;> simp, norm_one]
  have hnorm_mkN10 : ‖(⟨-1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨-1, 0⟩ : ℂ) = -1 by apply Complex.ext <;> simp, norm_neg, norm_one]
  have h := edge_eq_unitExp_of_angle_unit hv_c
    (by simp [y.initial, toC, hnorm_mkN10]) (by simp [y.terminal, toC, hnorm_mk10]) hθc
    (fun t => hθe t.1 t.2) hθ0 hθ1
  rw [h]; congr 1; funext t; apply Subtype.ext; dsimp [ofUnitExp]
  apply Prod.ext <;> dsimp <;> congr 1 <;> ring

private lemma bridge_edge_eq_halfFiber_par_left (x : Bridge (0, 1) 1 (-1)) :
    edge (fun t : I => (⟨deriv x.γ t, x.regular t⟩ : NZ)) =
      edge (fun t : I => (⟨segVec (-1, 0) (0, -1) t, by
        intro h
        have h1 : -(1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : -t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) +
      edge (fun t : I => (⟨segVec (0, -1) (1, 0) t, by
        intro h
        have h1 : t.1 = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.fst h
        have h2 : -(1 - t.1) = 0 := by simpa [segVec, smul_eq_mul] using congr_arg Prod.snd h
        linarith⟩ : NZ)) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθe⟩ := bridge_angle_par_left x
  rw [halfFiber_neg_one_eq_semicircle]
  have hv_c : Continuous (fun t : I => (⟨deriv x.γ t, x.regular t⟩ : NZ)) :=
    ((x.smooth.continuous_deriv (by decide)).comp continuous_subtype_val).subtype_mk _
  have hnorm_mk10 : ‖(⟨1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨1, 0⟩ : ℂ) = 1 by apply Complex.ext <;> simp, norm_one]
  have hnorm_mkN10 : ‖(⟨-1, 0⟩ : ℂ)‖ = 1 := by
    rw [show (⟨-1, 0⟩ : ℂ) = -1 by apply Complex.ext <;> simp, norm_neg, norm_one]
  have h := edge_eq_unitExp_of_angle_unit hv_c
    (by simp [x.initial, toC, hnorm_mk10]) (by simp [x.terminal, toC, hnorm_mkN10]) hθc
    (fun t => hθe t.1 t.2) hθ0 hθ1
  rw [h]
  have hc_semi : Continuous (fun t : I => ofUnitExp ((1 - t.1) * 0 + t.1 * (-π))) :=
    ((Real.continuous_cos.comp (by continuity)).prodMk
      (Real.continuous_sin.comp (by continuity))).subtype_mk _
  rw [edge_rev _ hc_semi]
  congr 1; funext s; apply Subtype.ext; dsimp [ofUnitExp]
  have harg : (1 - (1 - s.1)) * 0 + (1 - s.1) * (-π) = (π + s.1 * π) - 2 * π := by ring
  rw [harg]
  apply Prod.ext <;> simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma upper_half_angle_arccos {v : Plane} (hv : v ≠ 0) (hy : 0 ≤ v.2) :
    unitExp (Real.arccos (v.1 / ‖toC v‖)) = toC v / (‖toC v‖ : ℂ) := by
  have hr_pos : 0 < ‖toC v‖ := norm_pos_iff.mpr (mt (toC_eq_zero_iff _).mp hv)
  have hsq : v.1 ^ 2 + v.2 ^ 2 = ‖toC v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC, sq]
  have hle : |v.1 / ‖toC v‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    have h1 : |v.1| ^ 2 ≤ ‖toC v‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.2]
    nlinarith [abs_nonneg v.1, norm_nonneg (toC v)]
  have hmem : v.1 / ‖toC v‖ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hle
  have hcos : Real.cos (Real.arccos (v.1 / ‖toC v‖)) = v.1 / ‖toC v‖ :=
    Real.cos_arccos hmem.1 hmem.2
  have hsin : Real.sin (Real.arccos (v.1 / ‖toC v‖)) = v.2 / ‖toC v‖ := by
    rw [Real.sin_arccos]
    have hsub : 1 - (v.1 / ‖toC v‖) ^ 2 = (v.2 / ‖toC v‖) ^ 2 := by
      field_simp [hr_pos.ne']
      linarith
    rw [hsub, Real.sqrt_sq (div_nonneg hy hr_pos.le)]
  rw [unitExp_eq_cos_sin, hcos, hsin]
  apply Complex.ext <;> simp [toC]

end BridgeAssemblyAndAngles

section Fig4Case2

open Manifold

private noncomputable def u1Arc (s : ℝ) : Plane :=
  ((1 / 4) * Real.sin (π / 2 * s), (1 / 2) * (1 - Real.cos (π / 2 * s)))

private noncomputable def du1Arc (s : ℝ) : Plane :=
  ((π / 8) * Real.cos (π / 2 * s), (π / 4) * Real.sin (π / 2 * s))

private noncomputable def cTopArc (s : ℝ) : Plane :=
  (1 / 2 - (1 / 4) * Real.cos (π * s), 1 / 2 + (1 / 4) * Real.sin (π * s))

private noncomputable def dcTopArc (s : ℝ) : Plane :=
  ((π / 4) * Real.sin (π * s), (π / 4) * Real.cos (π * s))

private noncomputable def u3Arc (s : ℝ) : Plane :=
  (1 - (1 / 4) * Real.cos (π / 2 * s), (1 / 2) * (1 - Real.sin (π / 2 * s)))

private noncomputable def du3Arc (s : ℝ) : Plane :=
  ((π / 8) * Real.sin (π / 2 * s), -(π / 4) * Real.cos (π / 2 * s))

private lemma hasDerivAt_u1Arc (s : ℝ) : HasDerivAt u1Arc (du1Arc s) s := by
  have harg : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) s := by
    simpa using (hasDerivAt_id s).const_mul (π / 2)
  have h1 : HasDerivAt (fun x : ℝ => (1 / 4) * Real.sin (π / 2 * x))
      ((π / 8) * Real.cos (π / 2 * s)) s := by
    have := (Real.hasDerivAt_sin (π / 2 * s)).comp s harg
    exact (this.const_mul (1 / 4)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * (1 - Real.cos (π / 2 * x)))
      ((π / 4) * Real.sin (π / 2 * s)) s := by
    have := (Real.hasDerivAt_cos (π / 2 * s)).comp s harg
    exact ((this.const_sub 1).const_mul (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private lemma hasDerivAt_cTopArc (s : ℝ) : HasDerivAt cTopArc (dcTopArc s) s := by
  have harg : HasDerivAt (fun x : ℝ => π * x) π s := by
    simpa using (hasDerivAt_id s).const_mul π
  have h1 : HasDerivAt (fun x : ℝ => 1 / 2 - (1 / 4) * Real.cos (π * x))
      ((π / 4) * Real.sin (π * s)) s := by
    have := (Real.hasDerivAt_cos (π * s)).comp s harg
    exact ((this.const_mul (1 / 4)).const_sub (1 / 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 1 / 2 + (1 / 4) * Real.sin (π * x))
      ((π / 4) * Real.cos (π * s)) s := by
    have := (Real.hasDerivAt_sin (π * s)).comp s harg
    exact ((this.const_mul (1 / 4)).const_add (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private lemma hasDerivAt_u3Arc (s : ℝ) : HasDerivAt u3Arc (du3Arc s) s := by
  have harg : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) s := by
    simpa using (hasDerivAt_id s).const_mul (π / 2)
  have h1 : HasDerivAt (fun x : ℝ => 1 - (1 / 4) * Real.cos (π / 2 * x))
      ((π / 8) * Real.sin (π / 2 * s)) s := by
    have := (Real.hasDerivAt_cos (π / 2 * s)).comp s harg
    exact ((this.const_mul (1 / 4)).const_sub 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * (1 - Real.sin (π / 2 * x)))
      (-(π / 4) * Real.cos (π / 2 * s)) s := by
    have := (Real.hasDerivAt_sin (π / 2 * s)).comp s harg
    exact ((this.const_sub 1).const_mul (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private noncomputable def uC (t : ℝ) : Plane :=
  if t ≤ 1 / 3 then u1Arc (3 * t)
  else if t ≤ 2 / 3 then cTopArc (3 * t - 1)
  else u3Arc (3 * t - 2)

private noncomputable def duC (t : ℝ) : Plane :=
  if t ≤ 1 / 3 then (3 : ℝ) • du1Arc (3 * t)
  else if t ≤ 2 / 3 then (3 : ℝ) • dcTopArc (3 * t - 1)
  else (3 : ℝ) • du3Arc (3 * t - 2)

private lemma hasDerivAt_uC (t : ℝ) : HasDerivAt uC (duC t) t := by
  have h1 : ∀ x, HasDerivAt (fun z => u1Arc (3 * z)) ((3 : ℝ) • du1Arc (3 * x)) x := fun x => by
    have hz : HasDerivAt (fun z : ℝ => 3 * z) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
    exact (hasDerivAt_u1Arc (3 * x)).scomp x hz
  have h2 : ∀ x, HasDerivAt (fun z => cTopArc (3 * z - 1)) ((3 : ℝ) • dcTopArc (3 * x - 1)) x := fun x => by
    have hz : HasDerivAt (fun z : ℝ => 3 * z - 1) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).sub_const 1
    exact (hasDerivAt_cTopArc (3 * x - 1)).scomp x hz
  have h3 : ∀ x, HasDerivAt (fun z => u3Arc (3 * z - 2)) ((3 : ℝ) • du3Arc (3 * x - 2)) x := fun x => by
    have hz : HasDerivAt (fun z : ℝ => 3 * z - 2) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).sub_const 2
    exact (hasDerivAt_u3Arc (3 * x - 2)).scomp x hz
  have h23 : ∀ x, HasDerivAt (fun z => if z ≤ 2 / 3 then cTopArc (3 * z - 1) else u3Arc (3 * z - 2))
      (if x ≤ 2 / 3 then (3 : ℝ) • dcTopArc (3 * x - 1) else (3 : ℝ) • du3Arc (3 * x - 2)) x := by
    refine hasDerivAt_piecewise h2 h3 ?_ ?_
    · simp only [cTopArc, u3Arc]
      have ha : (3 : ℝ) * (2 / 3) - 1 = 1 := by norm_num
      have hb : (3 : ℝ) * (2 / 3) - 2 = 0 := by norm_num
      rw [ha, hb]; ext <;> simp <;> norm_num
    · simp only [dcTopArc, du3Arc]
      have ha : (3 : ℝ) * (2 / 3) - 1 = 1 := by norm_num
      have hb : (3 : ℝ) * (2 / 3) - 2 = 0 := by norm_num
      rw [ha, hb]; ext <;> simp <;> ring
  refine hasDerivAt_piecewise h1 h23 ?_ ?_ t
  · rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
    simp only [u1Arc, cTopArc]
    have ha : (3 : ℝ) * (1 / 3) = 1 := by norm_num
    rw [ha, sub_self]; ext <;> simp <;> norm_num
  · rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
    simp only [du1Arc, dcTopArc]
    have ha : (3 : ℝ) * (1 / 3) = 1 := by norm_num
    rw [ha, sub_self]; ext <;> simp <;> ring

private lemma continuous_uC : Continuous uC :=
  Differentiable.continuous (fun t => (hasDerivAt_uC t).differentiableAt)

private lemma continuous_duC : Continuous duC := by
  have hc1 : Continuous (fun z : ℝ => (3 : ℝ) • du1Arc (3 * z)) := by
    unfold du1Arc; fun_prop
  have hc2 : Continuous (fun z : ℝ => (3 : ℝ) • dcTopArc (3 * z - 1)) := by
    unfold dcTopArc; fun_prop
  have hc3 : Continuous (fun z : ℝ => (3 : ℝ) • du3Arc (3 * z - 2)) := by
    unfold du3Arc; fun_prop
  have hc23 := continuous_piecewise (c := 2 / 3) hc2 hc3 (by
    simp only [dcTopArc, du3Arc]
    have ha : (3 : ℝ) * (2 / 3) - 1 = 1 := by norm_num
    have hb : (3 : ℝ) * (2 / 3) - 2 = 0 := by norm_num
    rw [ha, hb]; ext <;> simp <;> ring)
  exact continuous_piecewise (c := 1 / 3) hc1 hc23 (by
    rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
    simp only [du1Arc, dcTopArc]
    have ha : (3 : ℝ) * (1 / 3) = 1 := by norm_num
    rw [ha, sub_self]; ext <;> simp <;> ring)

private lemma duC_fst_nonneg_and_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (duC t).1 ∧ duC t ≠ 0 := by
  unfold duC
  split_ifs with h1 h2
  · unfold du1Arc
    have hlo : 0 ≤ π / 2 * (3 * t) := by nlinarith [Real.pi_pos]
    have hhi : π / 2 * (3 * t) ≤ π / 2 := by nlinarith [Real.pi_pos]
    refine ⟨by simp [smul_eq_mul]; exact mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩), ?_⟩
    intro h0
    have ha : 3 * ((π / 8) * Real.cos (π / 2 * (3 * t))) = 0 := by
      simpa [smul_eq_mul] using congr_arg Prod.fst h0
    have hb : 3 * ((π / 4) * Real.sin (π / 2 * (3 * t))) = 0 := by
      simpa [smul_eq_mul] using congr_arg Prod.snd h0
    have hcos : Real.cos (π / 2 * (3 * t)) = 0 := by nlinarith [Real.pi_pos]
    have hsin : Real.sin (π / 2 * (3 * t)) = 0 := by nlinarith [Real.pi_pos]
    have hsq := Real.cos_sq_add_sin_sq (π / 2 * (3 * t))
    rw [hcos, hsin] at hsq; norm_num at hsq
  · unfold dcTopArc
    have hlo : 0 ≤ π * (3 * t - 1) := by nlinarith [Real.pi_pos]
    have hhi : π * (3 * t - 1) ≤ π := by nlinarith [Real.pi_pos]
    refine ⟨by simp [smul_eq_mul]; exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi), ?_⟩
    intro h0
    have ha : 3 * ((π / 4) * Real.sin (π * (3 * t - 1))) = 0 := by
      simpa [smul_eq_mul] using congr_arg Prod.fst h0
    have hb : 3 * ((π / 4) * Real.cos (π * (3 * t - 1))) = 0 := by
      simpa [smul_eq_mul] using congr_arg Prod.snd h0
    have hsin : Real.sin (π * (3 * t - 1)) = 0 := by nlinarith [Real.pi_pos]
    have hcos : Real.cos (π * (3 * t - 1)) = 0 := by nlinarith [Real.pi_pos]
    have hsq := Real.cos_sq_add_sin_sq (π * (3 * t - 1))
    rw [hcos, hsin] at hsq; norm_num at hsq
  · unfold du3Arc
    have hlo : 0 ≤ π / 2 * (3 * t - 2) := by nlinarith [Real.pi_pos]
    have hhi : π / 2 * (3 * t - 2) ≤ π / 2 := by nlinarith [Real.pi_pos]
    refine ⟨by simp [smul_eq_mul]; exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos])), ?_⟩
    intro h0
    have ha : 3 * ((π / 8) * Real.sin (π / 2 * (3 * t - 2))) = 0 := by
      simpa [smul_eq_mul] using congr_arg Prod.fst h0
    have hb : 3 * (-(π / 4) * Real.cos (π / 2 * (3 * t - 2))) = 0 := by
      simpa [smul_eq_mul] using congr_arg Prod.snd h0
    have hsin : Real.sin (π / 2 * (3 * t - 2)) = 0 := by nlinarith [Real.pi_pos]
    have hcos : Real.cos (π / 2 * (3 * t - 2)) = 0 := by nlinarith [Real.pi_pos]
    have hsq := Real.cos_sq_add_sin_sq (π / 2 * (3 * t - 2))
    rw [hcos, hsin] at hsq; norm_num at hsq

private noncomputable def vC (t : ℝ) : Plane := (1, 1) - uC t
private noncomputable def U_f4 (s t : ℝ) : Plane := (1 - s) • (t, 0) + s • uC t
private noncomputable def V_f4 (s t : ℝ) : Plane := (1 - s) • (1 - t, 1) + s • vC t

private lemma hasDerivAt_U_f4 (s t : ℝ) :
    HasDerivAt (U_f4 s) ((1 - s) • ((1, 0) : Plane) + s • duC t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1, 0) : Plane) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  exact (h1.const_smul (1 - s)).add ((hasDerivAt_uC t).const_smul s)

private lemma hasDerivAt_V_f4 (s t : ℝ) :
    HasDerivAt (V_f4 s) ((1 - s) • ((-1, 0) : Plane) + s • (-duC t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x, (1 : ℝ))) ((-1, 0) : Plane) t :=
    ((hasDerivAt_id t).const_sub 1).prodMk (hasDerivAt_const t (1 : ℝ))
  have h2 : HasDerivAt vC (-duC t) t :=
    ((hasDerivAt_uC t).const_sub ((1 : ℝ), (1 : ℝ))).congr_deriv (by simp)
  exact (h1.const_smul (1 - s)).add (h2.const_smul s)

private noncomputable def C_f4 (t : ℝ) : Plane :=
  (1 / 2 - (1 / 4) * Real.cos (2 * π * t), 1 / 2 + (1 / 4) * Real.sin (2 * π * t))

private lemma hasDerivAt_C_f4 (t : ℝ) :
    HasDerivAt C_f4 ((π / 2) * Real.sin (2 * π * t), (π / 2) * Real.cos (2 * π * t)) t := by
  have harg : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h1 : HasDerivAt (fun x : ℝ => 1 / 2 - (1 / 4) * Real.cos (2 * π * x))
      ((π / 2) * Real.sin (2 * π * t)) t := by
    have := (Real.hasDerivAt_cos (2 * π * t)).comp t harg
    exact ((this.const_mul (1 / 4)).const_sub (1 / 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 1 / 2 + (1 / 4) * Real.sin (2 * π * x))
      ((π / 2) * Real.cos (2 * π * t)) t := by
    have := (Real.hasDerivAt_sin (2 * π * t)).comp t harg
    exact ((this.const_mul (1 / 4)).const_add (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private noncomputable def xC (t : ℝ) : Plane :=
  ((1 / 4) * Real.sin (π * t), (1 / 2) * (1 - Real.cos (π * t)))

private noncomputable def yC (t : ℝ) : Plane := (1, 1) - xC t

private lemma hasDerivAt_xC (t : ℝ) :
    HasDerivAt xC ((π / 4) * Real.cos (π * t), (π / 2) * Real.sin (π * t)) t := by
  have harg : HasDerivAt (fun x : ℝ => π * x) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h1 : HasDerivAt (fun x : ℝ => (1 / 4) * Real.sin (π * x))
      ((π / 4) * Real.cos (π * t)) t := by
    have := (Real.hasDerivAt_sin (π * t)).comp t harg
    exact (this.const_mul (1 / 4)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * (1 - Real.cos (π * x)))
      ((π / 2) * Real.sin (π * t)) t := by
    have := (Real.hasDerivAt_cos (π * t)).comp t harg
    exact ((this.const_sub 1).const_mul (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private lemma hasDerivAt_yC (t : ℝ) :
    HasDerivAt yC (-(π / 4) * Real.cos (π * t), -(π / 2) * Real.sin (π * t)) t := by
  exact ((hasDerivAt_xC t).const_sub ((1 : ℝ), (1 : ℝ))).congr_deriv (by ext <;> simp <;> ring)

private lemma xC_deriv_ne_zero (t : ℝ) : deriv xC t ≠ 0 := by
  rw [(hasDerivAt_xC t).deriv]
  intro h0
  have ha : (π / 4) * Real.cos (π * t) = 0 := congr_arg Prod.fst h0
  have hb : (π / 2) * Real.sin (π * t) = 0 := congr_arg Prod.snd h0
  have hcos : Real.cos (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsin : Real.sin (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsq := Real.cos_sq_add_sin_sq (π * t)
  rw [hcos, hsin] at hsq; norm_num at hsq

private lemma yC_deriv_ne_zero (t : ℝ) : deriv yC t ≠ 0 := by
  rw [(hasDerivAt_yC t).deriv]
  intro h0
  have ha : -(π / 4) * Real.cos (π * t) = 0 := congr_arg Prod.fst h0
  have hb : -(π / 2) * Real.sin (π * t) = 0 := congr_arg Prod.snd h0
  have hcos : Real.cos (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsin : Real.sin (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsq := Real.cos_sq_add_sin_sq (π * t)
  rw [hcos, hsin] at hsq; norm_num at hsq

private lemma xC_angle :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ θ 0 = 0 ∧ θ 1 = π ∧
      ∀ t ∈ I, unitExp (θ t) = toC (deriv xC t) / (‖toC (deriv xC t)‖ : ℂ) := by
  refine ⟨fun t => Real.arccos ((deriv xC t).1 / ‖toC (deriv xC t)‖), ?_, ?_, ?_, ?_⟩
  · have hd : Continuous (fun t => deriv xC t) := by
      have : (fun t => deriv xC t) = fun t => ((π / 4) * Real.cos (π * t), (π / 2) * Real.sin (π * t)) :=
        funext fun t => (hasDerivAt_xC t).deriv
      rw [this]; fun_prop
    refine (Real.continuous_arccos.comp ((continuous_fst.comp hd).div
      (continuous_norm.comp (continuous_toC.comp hd))
      (fun t => norm_ne_zero_iff.mpr (mt (toC_eq_zero_iff _).mp (xC_deriv_ne_zero t))))).continuousOn
  · dsimp; rw [(hasDerivAt_xC 0).deriv]
    have hpos : 0 < π / 4 := by positivity
    have h1 : toC ((π / 4) * Real.cos (π * 0), (π / 2) * Real.sin (π * 0)) = ((π / 4 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [toC]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simp [div_self hpos.ne']
  · dsimp; rw [(hasDerivAt_xC 1).deriv]
    have hpos : 0 < π / 4 := by positivity
    have h1 : toC ((π / 4) * Real.cos (π * 1), (π / 2) * Real.sin (π * 1)) = ((-(π / 4) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [toC]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
    simp [div_self hpos.ne']
  · intro t ht
    apply upper_half_angle_arccos (xC_deriv_ne_zero t)
    rw [(hasDerivAt_xC t).deriv]
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos]))

private lemma yC_angle :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ θ 0 = π ∧ θ 1 = 2 * π ∧
      ∀ t ∈ I, unitExp (θ t) = toC (deriv yC t) / (‖toC (deriv yC t)‖ : ℂ) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθe⟩ := xC_angle
  refine ⟨fun t => θ t + π, hθc.add continuousOn_const, by dsimp; rw [hθ0, zero_add],
    by dsimp; rw [hθ1]; ring, fun t ht => ?_⟩
  have hneg : deriv yC t = -deriv xC t := by
    rw [(hasDerivAt_yC t).deriv, (hasDerivAt_xC t).deriv]; ext <;> simp
  rw [hneg, toC_neg, norm_neg, neg_div, unitExp_add, unitExp_pi, mul_neg_one, hθe t ht]

private lemma push_basepoint
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) (p v : Plane) (hv : v ≠ 0) :
    (B.push p v).1.1 = B.φ p := by
  obtain ⟨r, _, h⟩ := B.forward p v hv
  rw [h]

private lemma bdry2_map {X Y : Type} (f : Y → X) (sq : List (I × I → Y)) (deg : List Y) :
    bdry2 (sq.map (fun H => f ∘ H)) (deg.map f) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun a : I → Y => f ∘ a) (bdry2 sq deg) := by
  have hsq : ∀ l : List (I × I → Y),
      ((l.map (fun H => f ∘ H)).map sqBdry).sum =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun a : I → Y => f ∘ a) (l.map sqBdry).sum := by
    intro l
    induction l with
    | nil => simp
    | cons H t ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
      congr 1
      simp only [sqBdry, gen, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
  have hdeg : ∀ l : List Y,
      ((l.map f).map (fun p => gen (fun _ : I => p))).sum =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun a : I → Y => f ∘ a)
        (l.map (fun p => gen (fun _ : I => p))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
      congr 1
      simp only [gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
  simp only [bdry2, map_add, hsq, hdeg]

private lemma exists_inFiber_of_modb_NZ
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) (p : Plane) {cNZ : Chains NZ}
    (hc : (Submodule.Quotient.mk cNZ : ModB NZ) = 0) :
    ∃ sq deg, InFiber (B.φ p) sq deg ∧
      bdry2 sq deg = Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (fun a : I → NZ => (fun v : NZ => B.push p v.1) ∘ a) cNZ := by
  let f : NZ → UM M := fun v => B.push p v.1
  have hf : Continuous f :=
    B.continuous.comp_continuous (continuous_const.prodMk continuous_subtype_val) (fun v => v.2)
  obtain ⟨sqNZ, degNZ, hsqNZ, hbdry⟩ := exists_chain2_of_modb_zero hc
  refine ⟨sqNZ.map (fun H => f ∘ H), degNZ.map f, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
    exact ⟨hf.comp (hsqNZ K hK), fun z => push_basepoint B p (K z).1 (K z).2⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨v, _, rfl⟩
    exact push_basepoint B p v.1 v.2
  · rw [bdry2_map, hbdry]

private lemma valid2_liftH_of_regHom
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) {F : ℝ → ℝ → Plane} {p₀ p₁ v₀ v₁ : Plane}
    (hF : RegHom F p₀ p₁ v₀ v₁) (hv0 : v₀ ≠ 0) (hv1 : v₁ ≠ 0) :
    Continuous (liftH B.push F) ∧
    sqBdry (liftH B.push F) =
      gen (cLift B.push (F 0)) + gen (cLift B.push (F 1)) +
      gen (fun _ : I => B.push p₀ v₀) + gen (fun _ : I => B.push p₁ v₁) := by
  rcases hF with ⟨hcF, hcdF, hreg, hend⟩
  have hcont : Continuous (liftH B.push F) := by
    have h1 : Continuous (fun p : I × I => F p.1.1 p.2.1) :=
      hcF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.2, p.2.2⟩)
    have h2 : Continuous (fun p : I × I => deriv (F p.1.1) p.2.1) :=
      hcdF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.2, p.2.2⟩)
    exact B.continuous.comp_continuous (h1.prodMk h2) (fun p => hreg p.1 p.2)
  refine ⟨hcont, ?_⟩
  have hs0 : (fun s : I => liftH B.push F (s, 0)) = fun _ : I => B.push p₀ v₀ := by
    funext s; dsimp [liftH]
    obtain ⟨hp0, _, ⟨r, hr, hd0⟩, _⟩ := hend s
    rw [hp0, hd0, push_smul_pos B hv0 hr]
  have hs1 : (fun s : I => liftH B.push F (s, 1)) = fun _ : I => B.push p₁ v₁ := by
    funext s; dsimp [liftH]
    obtain ⟨_, hp1, _, ⟨r, hr, hd1⟩⟩ := hend s
    rw [hp1, hd1, push_smul_pos B hv1 hr]
  unfold sqBdry
  rw [hs0, hs1]
  have h0t : (fun t : I => liftH B.push F (0, t)) = cLift B.push (F 0) := by
    funext t; simp [liftH, cLift]
  have h1t : (fun t : I => liftH B.push F (1, t)) = cLift B.push (F 1) := by
    funext t; simp [liftH, cLift]
  rw [h0t, h1t]
  abel

private lemma revLift_revLift
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (e : I → UM M) : revLift (revLift e) = e := by
  funext t
  dsimp [revLift, revP]
  rw [negUM_negUM]
  congr 1; ext; dsimp; ring

private lemma valid2_rev2Sq
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (R : OrientRot M) {a b : I → UM M} (ha : Continuous a) (hb : Continuous b)
    (h01 : a 0 = b 1) (h10 : a 1 = b 0) :
    Valid2 (rev2Sq R a b) [] (gen a + gen b + gen (revLift a) + gen (revLift b)) := by
  have hna : Continuous (negUM M ∘ a) := by
    have hfun : negUM M ∘ a = fun t => R.rot π (a t) := funext fun t => (R.rot_pi (a t)).symm
    rw [hfun]
    exact R.continuous.comp (continuous_const.prodMk ha)
  have hnb : Continuous (negUM M ∘ b) := by
    have hfun : negUM M ∘ b = fun t => R.rot π (b t) := funext fun t => (R.rot_pi (b t)).symm
    rw [hfun]
    exact R.continuous.comp (continuous_const.prodMk hb)
  refine ⟨?_, ?_⟩
  · intro H hH
    simp only [rev2Sq, List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl
    · exact R.continuous.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
        (ha.comp continuous_snd))
    · exact R.continuous.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
        (hb.comp continuous_snd))
    · exact continuous_revSq hna
    · exact continuous_revSq hnb
  · have hrot_a : sqBdry (rotSq R.rot a) =
        gen a + gen (negUM M ∘ a) + gen (fun s : I => R.rot (π * s.1) (a 0)) +
        gen (fun s : I => R.rot (π * s.1) (a 1)) := by
      have h0 : (fun t : I => rotSq R.rot a (0, t)) = a := by
        funext t; dsimp [rotSq]; simp [R.rot_zero]
      have h1 : (fun t : I => rotSq R.rot a (1, t)) = negUM M ∘ a := by
        funext t; dsimp [rotSq]; simp [R.rot_pi]
      unfold sqBdry; rw [h0, h1]; abel
    have hrot_b : sqBdry (rotSq R.rot b) =
        gen b + gen (negUM M ∘ b) + gen (fun s : I => R.rot (π * s.1) (a 1)) +
        gen (fun s : I => R.rot (π * s.1) (a 0)) := by
      have h0 : (fun t : I => rotSq R.rot b (0, t)) = b := by
        funext t; dsimp [rotSq]; simp [R.rot_zero]
      have h1 : (fun t : I => rotSq R.rot b (1, t)) = negUM M ∘ b := by
        funext t; dsimp [rotSq]; simp [R.rot_pi]
      have hs0 : (fun s : I => rotSq R.rot b (s, 0)) = fun s : I => R.rot (π * s.1) (a 1) := by
        funext s; dsimp [rotSq]; rw [h10]
      have hs1 : (fun s : I => rotSq R.rot b (s, 1)) = fun s : I => R.rot (π * s.1) (a 0) := by
        funext s; dsimp [rotSq]; rw [h01]
      unfold sqBdry; rw [h0, h1, hs0, hs1]; abel
    have hra : revP (negUM M ∘ a) = revLift a := rfl
    have hrb : revP (negUM M ∘ b) = revLift b := rfl
    simp only [bdry2, rev2Sq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hrot_a, hrot_b, sqBdry_revSq, hra, hrb]
    have h1 : gen (negUM M ∘ a) + gen (negUM M ∘ a) = 0 := chains_add_self _
    have h2 : gen (negUM M ∘ b) + gen (negUM M ∘ b) = 0 := chains_add_self _
    have h3 : gen (fun s : I => R.rot (π * s.1) (a 0)) + gen (fun s : I => R.rot (π * s.1) (a 0)) = 0 :=
      chains_add_self _
    have h4 : gen (fun s : I => R.rot (π * s.1) (a 1)) + gen (fun s : I => R.rot (π * s.1) (a 1)) = 0 :=
      chains_add_self _
    have hsum :
        (gen a + gen (negUM M ∘ a) + gen (fun s : I => R.rot (π * s.1) (a 0)) +
          gen (fun s : I => R.rot (π * s.1) (a 1))) +
        ((gen b + gen (negUM M ∘ b) + gen (fun s : I => R.rot (π * s.1) (a 1)) +
          gen (fun s : I => R.rot (π * s.1) (a 0))) +
        ((gen (negUM M ∘ a) + gen (revLift a)) + (gen (negUM M ∘ b) + gen (revLift b)))) =
        (gen (negUM M ∘ a) + gen (negUM M ∘ a)) + (gen (negUM M ∘ b) + gen (negUM M ∘ b)) +
        (gen (fun s : I => R.rot (π * s.1) (a 0)) + gen (fun s : I => R.rot (π * s.1) (a 0))) +
        (gen (fun s : I => R.rot (π * s.1) (a 1)) + gen (fun s : I => R.rot (π * s.1) (a 1))) +
        (gen a + gen b + gen (revLift a) + gen (revLift b)) := by abel
    rw [hsum, h1, h2, h3, h4]
    simp

private lemma revLift_oldP_01
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) :
    revLift (oldP B.push (0, 1) 1) = oldP B.push (1, 1) (-1) := by
  funext t
  dsimp [revLift, revP, oldP]
  have h10 : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h => by have := congr_arg Prod.fst h; norm_num at this
  rw [← push_neg B h10]
  exact congr_arg₂ B.push (by ext <;> simp; ring) (by ext <;> simp)

private lemma fig4_cut2
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) :
    let t1 : I := ⟨1 / 3, by norm_num, by norm_num⟩
    let t2 : I := ⟨2 / 3, by norm_num, by norm_num⟩
    Cut2 (cLift B.push (U_f4 1)) (cLift B.push (V_f4 1))
      (cLift B.push xC) (cLift B.push yC) (cLift B.push C_f4) t1 t2 := by
  intro t1 t2
  have hU1_eq : U_f4 1 = uC := by funext t; simp [U_f4]
  have hV1_eq : V_f4 1 = vC := by funext t; simp [V_f4]
  rw [hU1_eq, hV1_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- subP xC 0 half = subP uC 0 t1
    funext s; dsimp [subP, sp, cLift, half, t1]
    have hsp1 : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * s.1 := by ring
    have hsp2 : (1 - s.1) * 0 + s.1 * (1 / 3 : ℝ) = (1 / 3 : ℝ) * s.1 := by ring
    rw [hsp1, hsp2, (hasDerivAt_xC _).deriv, (hasDerivAt_uC _).deriv]
    have hle : (1 / 3 : ℝ) * s.1 ≤ 1 / 3 := by nlinarith [s.2.2]
    have hpos : xC ((1 / 2 : ℝ) * s.1) = uC ((1 / 3 : ℝ) * s.1) := by
      have ha : π / 2 * (3 * ((1 / 3 : ℝ) * s.1)) = π * ((1 / 2 : ℝ) * s.1) := by ring
      simp only [uC, if_pos hle, u1Arc, xC, ha]
    have hder : ((π / 4) * Real.cos (π * ((1 / 2 : ℝ) * s.1)), (π / 2) * Real.sin (π * ((1 / 2 : ℝ) * s.1))) =
        (2 / 3 : ℝ) • duC ((1 / 3 : ℝ) * s.1) := by
      simp only [duC, if_pos hle, du1Arc]
      have ha : π / 2 * (3 * ((1 / 3 : ℝ) * s.1)) = π * ((1 / 2 : ℝ) * s.1) := by ring
      rw [ha]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    rw [hpos, hder]
    exact push_smul_pos B (duC_fst_nonneg_and_ne_zero (by nlinarith [s.2.1]) (by nlinarith [s.2.2])).2 (by norm_num)
  · -- subP xC half 1 = subP vC t2 1
    funext t; dsimp [subP, sp, cLift, half, t2]
    have hsp1 : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = (1 + t.1) / 2 := by ring
    have hsp2 : (1 - t.1) * (2 / 3 : ℝ) + t.1 * 1 = (2 + t.1) / 3 := by ring
    rw [hsp1, hsp2]
    have hdv : HasDerivAt vC (-duC ((2 + t.1) / 3)) ((2 + t.1) / 3) :=
      ((hasDerivAt_uC _).const_sub ((1 : ℝ), (1 : ℝ))).congr_deriv (by simp)
    rw [(hasDerivAt_xC _).deriv, hdv.deriv]
    have harg_x : π * ((1 + t.1) / 2) = π / 2 * t.1 + π / 2 := by ring
    have hpos : xC ((1 + t.1) / 2) = vC ((2 + t.1) / 3) := by
      simp only [vC, uC]
      by_cases ht0 : t.1 = 0
      · rw [ht0, if_neg (by norm_num : ¬ ((2 + 0) / 3 : ℝ) ≤ 1 / 3),
            if_pos (by norm_num : ((2 + 0) / 3 : ℝ) ≤ 2 / 3)]
        simp only [xC, cTopArc]
        have ha : (3 : ℝ) * ((2 + 0) / 3) - 1 = 1 := by norm_num
        have hb : π * ((1 + 0) / 2 : ℝ) = π / 2 := by ring
        rw [ha, hb]; apply Prod.ext <;> simp <;> norm_num
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [if_neg (by linarith), if_neg (by linarith)]
        simp only [xC, u3Arc]
        have h3 : 3 * ((2 + t.1) / 3) - 2 = t.1 := by ring
        rw [h3, harg_x, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
        apply Prod.ext <;> simp <;> ring
    have hder : ((π / 4) * Real.cos (π * ((1 + t.1) / 2)), (π / 2) * Real.sin (π * ((1 + t.1) / 2))) =
        (2 / 3 : ℝ) • (-duC ((2 + t.1) / 3)) := by
      simp only [duC]
      by_cases ht0 : t.1 = 0
      · rw [ht0, if_neg (by norm_num : ¬ ((2 + 0) / 3 : ℝ) ≤ 1 / 3),
            if_pos (by norm_num : ((2 + 0) / 3 : ℝ) ≤ 2 / 3)]
        simp only [dcTopArc]
        have ha : (3 : ℝ) * ((2 + 0) / 3) - 1 = 1 := by norm_num
        have hb : π * ((1 + 0) / 2 : ℝ) = π / 2 := by ring
        rw [ha, hb]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [if_neg (by linarith), if_neg (by linarith)]
        simp only [du3Arc]
        have h3 : 3 * ((2 + t.1) / 3) - 2 = t.1 := by ring
        rw [h3, harg_x, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    rw [hpos, hder]
    exact push_smul_pos B (neg_ne_zero.mpr (duC_fst_nonneg_and_ne_zero (by linarith [t.2.1]) (by linarith [t.2.2])).2) (by norm_num)
  · -- subP yC 0 half = subP vC 0 t1
    funext s; dsimp [subP, sp, cLift, half, t1]
    have hsp1 : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * s.1 := by ring
    have hsp2 : (1 - s.1) * 0 + s.1 * (1 / 3 : ℝ) = (1 / 3 : ℝ) * s.1 := by ring
    rw [hsp1, hsp2]
    have hdv : HasDerivAt vC (-duC ((1 / 3 : ℝ) * s.1)) ((1 / 3 : ℝ) * s.1) :=
      ((hasDerivAt_uC _).const_sub ((1 : ℝ), (1 : ℝ))).congr_deriv (by simp)
    rw [(hasDerivAt_yC _).deriv, hdv.deriv]
    have hle : (1 / 3 : ℝ) * s.1 ≤ 1 / 3 := by nlinarith [s.2.2]
    have hpos : yC ((1 / 2 : ℝ) * s.1) = vC ((1 / 3 : ℝ) * s.1) := by
      simp only [yC, vC, uC, if_pos hle, u1Arc, xC]
      have ha : π / 2 * (3 * ((1 / 3 : ℝ) * s.1)) = π * ((1 / 2 : ℝ) * s.1) := by ring
      rw [ha]
    have hder : (-(π / 4) * Real.cos (π * ((1 / 2 : ℝ) * s.1)), -(π / 2) * Real.sin (π * ((1 / 2 : ℝ) * s.1))) =
        (2 / 3 : ℝ) • (-duC ((1 / 3 : ℝ) * s.1)) := by
      simp only [duC, if_pos hle, du1Arc]
      have ha : π / 2 * (3 * ((1 / 3 : ℝ) * s.1)) = π * ((1 / 2 : ℝ) * s.1) := by ring
      rw [ha]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    rw [hpos, hder]
    exact push_smul_pos B (neg_ne_zero.mpr (duC_fst_nonneg_and_ne_zero (by nlinarith [s.2.1]) (by nlinarith [s.2.2])).2) (by norm_num)
  · -- subP yC half 1 = subP uC t2 1
    funext t; dsimp [subP, sp, cLift, half, t2]
    have hsp1 : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = (1 + t.1) / 2 := by ring
    have hsp2 : (1 - t.1) * (2 / 3 : ℝ) + t.1 * 1 = (2 + t.1) / 3 := by ring
    rw [hsp1, hsp2, (hasDerivAt_yC _).deriv, (hasDerivAt_uC _).deriv]
    have harg_x : π * ((1 + t.1) / 2) = π / 2 * t.1 + π / 2 := by ring
    have hpos : yC ((1 + t.1) / 2) = uC ((2 + t.1) / 3) := by
      simp only [yC, uC]
      by_cases ht0 : t.1 = 0
      · rw [ht0, if_neg (by norm_num : ¬ ((2 + 0) / 3 : ℝ) ≤ 1 / 3),
            if_pos (by norm_num : ((2 + 0) / 3 : ℝ) ≤ 2 / 3)]
        simp only [xC, cTopArc]
        have ha : (3 : ℝ) * ((2 + 0) / 3) - 1 = 1 := by norm_num
        have hb : π * ((1 + 0) / 2 : ℝ) = π / 2 := by ring
        rw [ha, hb]; apply Prod.ext <;> simp <;> norm_num
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [if_neg (by linarith), if_neg (by linarith)]
        simp only [xC, u3Arc]
        have h3 : 3 * ((2 + t.1) / 3) - 2 = t.1 := by ring
        rw [h3, harg_x, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
        apply Prod.ext <;> simp <;> ring
    have hder : (-(π / 4) * Real.cos (π * ((1 + t.1) / 2)), -(π / 2) * Real.sin (π * ((1 + t.1) / 2))) =
        (2 / 3 : ℝ) • duC ((2 + t.1) / 3) := by
      simp only [duC]
      by_cases ht0 : t.1 = 0
      · rw [ht0, if_neg (by norm_num : ¬ ((2 + 0) / 3 : ℝ) ≤ 1 / 3),
            if_pos (by norm_num : ((2 + 0) / 3 : ℝ) ≤ 2 / 3)]
        simp only [dcTopArc]
        have ha : (3 : ℝ) * ((2 + 0) / 3) - 1 = 1 := by norm_num
        have hb : π * ((1 + 0) / 2 : ℝ) = π / 2 := by ring
        rw [ha, hb]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [if_neg (by linarith), if_neg (by linarith)]
        simp only [du3Arc]
        have h3 : 3 * ((2 + t.1) / 3) - 2 = t.1 := by ring
        rw [h3, harg_x, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    rw [hpos, hder]
    exact push_smul_pos B (duC_fst_nonneg_and_ne_zero (by linarith [t.2.1]) (by linarith [t.2.2])).2 (by norm_num)
  · -- subP C_f4 0 half = subP uC t1 t2
    funext s; dsimp [subP, sp, cLift, half, t1, t2]
    have hsp1 : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * s.1 := by ring
    have hsp2 : (1 - s.1) * (1 / 3 : ℝ) + s.1 * (2 / 3 : ℝ) = (1 + s.1) / 3 := by ring
    rw [hsp1, hsp2, (hasDerivAt_C_f4 _).deriv, (hasDerivAt_uC _).deriv]
    have hpos : C_f4 ((1 / 2 : ℝ) * s.1) = uC ((1 + s.1) / 3) := by
      simp only [C_f4, uC]
      by_cases hs0 : s.1 = 0
      · rw [hs0, if_pos (by norm_num : ((1 + 0) / 3 : ℝ) ≤ 1 / 3)]
        simp only [u1Arc]
        have ha : (3 : ℝ) * ((1 + 0) / 3) = 1 := by norm_num
        rw [ha]; apply Prod.ext <;> simp <;> norm_num
      · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        rw [if_neg (by linarith), if_pos (by linarith [s.2.2])]
        simp only [cTopArc]
        have ha : 2 * π * ((1 / 2 : ℝ) * s.1) = π * (3 * ((1 + s.1) / 3) - 1) := by ring
        rw [ha]
    have hder : ((π / 2) * Real.sin (2 * π * ((1 / 2 : ℝ) * s.1)),
        (π / 2) * Real.cos (2 * π * ((1 / 2 : ℝ) * s.1))) = (2 / 3 : ℝ) • duC ((1 + s.1) / 3) := by
      simp only [duC]
      by_cases hs0 : s.1 = 0
      · rw [hs0, if_pos (by norm_num : ((1 + 0) / 3 : ℝ) ≤ 1 / 3)]
        simp only [du1Arc]
        have ha : (3 : ℝ) * ((1 + 0) / 3) = 1 := by norm_num
        rw [ha]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
      · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        rw [if_neg (by linarith), if_pos (by linarith [s.2.2])]
        simp only [dcTopArc]
        have h3 : 3 * ((1 + s.1) / 3) - 1 = s.1 := by ring
        have ha : 2 * π * ((1 / 2 : ℝ) * s.1) = π * s.1 := by ring
        rw [h3, ha]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    rw [hpos, hder]
    exact push_smul_pos B (duC_fst_nonneg_and_ne_zero (by linarith [s.2.1]) (by linarith [s.2.2])).2 (by norm_num)
  · -- subP C_f4 half 1 = subP vC t1 t2
    funext t; dsimp [subP, sp, cLift, half, t1, t2]
    have hsp1 : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = (1 + t.1) / 2 := by ring
    have hsp2 : (1 - t.1) * (1 / 3 : ℝ) + t.1 * (2 / 3 : ℝ) = (1 + t.1) / 3 := by ring
    rw [hsp1, hsp2]
    have hdv : HasDerivAt vC (-duC ((1 + t.1) / 3)) ((1 + t.1) / 3) :=
      ((hasDerivAt_uC _).const_sub ((1 : ℝ), (1 : ℝ))).congr_deriv (by simp)
    rw [(hasDerivAt_C_f4 _).deriv, hdv.deriv]
    have harg : 2 * π * ((1 + t.1) / 2) = π * t.1 + π := by ring
    have hpos : C_f4 ((1 + t.1) / 2) = vC ((1 + t.1) / 3) := by
      simp only [C_f4, vC, uC]
      by_cases ht0 : t.1 = 0
      · rw [ht0, if_pos (by norm_num : ((1 + 0) / 3 : ℝ) ≤ 1 / 3)]
        simp only [u1Arc]
        have ha : (3 : ℝ) * ((1 + 0) / 3) = 1 := by norm_num
        have hb : 2 * π * ((1 + 0) / 2 : ℝ) = π := by ring
        rw [ha, hb]; apply Prod.ext <;> simp <;> norm_num
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [if_neg (by linarith), if_pos (by linarith [t.2.2])]
        simp only [cTopArc]
        have h3 : 3 * ((1 + t.1) / 3) - 1 = t.1 := by ring
        rw [h3, harg, Real.cos_add_pi, Real.sin_add_pi]
        apply Prod.ext <;> simp <;> ring
    have hder : ((π / 2) * Real.sin (2 * π * ((1 + t.1) / 2)),
        (π / 2) * Real.cos (2 * π * ((1 + t.1) / 2))) = (2 / 3 : ℝ) • (-duC ((1 + t.1) / 3)) := by
      simp only [duC]
      by_cases ht0 : t.1 = 0
      · rw [ht0, if_pos (by norm_num : ((1 + 0) / 3 : ℝ) ≤ 1 / 3)]
        simp only [du1Arc]
        have ha : (3 : ℝ) * ((1 + 0) / 3) = 1 := by norm_num
        have hb : 2 * π * ((1 + 0) / 2 : ℝ) = π := by ring
        rw [ha, hb]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [if_neg (by linarith), if_pos (by linarith [t.2.2])]
        simp only [dcTopArc]
        have h3 : 3 * ((1 + t.1) / 3) - 1 = t.1 := by ring
        rw [h3, harg, Real.sin_add_pi, Real.cos_add_pi]
        apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    rw [hpos, hder]
    exact push_smul_pos B (neg_ne_zero.mpr (duC_fst_nonneg_and_ne_zero (by linarith [t.2.1]) (by linarith [t.2.2])).2) (by norm_num)

private lemma fig4_radSq_valid
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) :
    Valid2 [radSq B.push C_f4] []
      (gen (cLift B.push C_f4) + gen (fun t : I => B.push 0 (deriv C_f4 t))) := by
  have hne : ∀ t : ℝ, ((π / 2) * Real.sin (2 * π * t), (π / 2) * Real.cos (2 * π * t)) ≠ 0 := by
    intro t h0
    have ha : (π / 2) * Real.sin (2 * π * t) = 0 := congr_arg Prod.fst h0
    have hb : (π / 2) * Real.cos (2 * π * t) = 0 := congr_arg Prod.snd h0
    have hsin : Real.sin (2 * π * t) = 0 := by nlinarith [Real.pi_pos]
    have hcos : Real.cos (2 * π * t) = 0 := by nlinarith [Real.pi_pos]
    have hsq := Real.cos_sq_add_sin_sq (2 * π * t)
    rw [hcos, hsin] at hsq; norm_num at hsq
  have hcont : Continuous (radSq B.push C_f4) := by
    have hfun : radSq B.push C_f4 = fun p : I × I =>
        B.push ((1 - (p.1 : ℝ)) • C_f4 p.2)
          ((π / 2) * Real.sin (2 * π * p.2), (π / 2) * Real.cos (2 * π * p.2)) :=
      funext fun p => by simp [radSq, (hasDerivAt_C_f4 p.2.1).deriv]
    rw [hfun]
    have hc1 : Continuous (fun p : I × I => (1 - (p.1 : ℝ)) • C_f4 p.2) := by
      unfold C_f4; fun_prop
    exact B.continuous.comp_continuous (hc1.prodMk (by fun_prop)) (fun p => hne p.2.1)
  refine ⟨fun H hH => by rcases List.mem_singleton.mp hH with rfl; exact hcont, ?_⟩
  rw [bdry2_single_sq]
  have h0 : (fun t : I => radSq B.push C_f4 (0, t)) = cLift B.push C_f4 := by
    funext t; simp [radSq, cLift]
  have h1 : (fun t : I => radSq B.push C_f4 (1, t)) = fun t : I => B.push 0 (deriv C_f4 t) := by
    funext t; simp [radSq]
  have hs01 : (fun s : I => radSq B.push C_f4 (s, 0)) = fun s : I => radSq B.push C_f4 (s, 1) := by
    funext s; dsimp [radSq]
    have hC01 : C_f4 0 = C_f4 1 := by simp [C_f4]
    have hd01 : deriv C_f4 0 = deriv C_f4 1 := by
      rw [(hasDerivAt_C_f4 0).deriv, (hasDerivAt_C_f4 1).deriv]; simp
    rw [hC01, hd01]
  unfold sqBdry
  rw [h0, h1, hs01, chains_add_self, add_zero]

private lemma fig4_fiber_chain
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) :
    ∃ fSq fDeg, InFiber (B.φ 0) fSq fDeg ∧
      bdry2 fSq fDeg = gen (fun t : I => B.push 0 (deriv C_f4 t)) + zCh B.push := by
  have hd_eq : ∀ t : I, deriv C_f4 t.1 = (π / 2) • (ofUnitExp (π / 2 - 2 * π * t.1)).1 := by
    intro t
    rw [(hasDerivAt_C_f4 t.1).deriv]
    dsimp [ofUnitExp]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hshift_ang : edge (fun t : I => ofUnitExp (π / 2 - 2 * π * t.1)) =
      edge (fun t : I => ofUnitExp (-2 * π * t.1)) := by
    let H : I × I → NZ := fun p => ofUnitExp ((1 - p.1.1) * (π / 2) - 2 * π * p.2.1)
    have hH : Continuous H := by
      have hang : Continuous (fun p : I × I => (1 - p.1.1) * (π / 2) - 2 * π * p.2.1) := by fun_prop
      exact ((Real.continuous_cos.comp hang).prodMk (Real.continuous_sin.comp hang)).subtype_mk _
    have hsq := edge_eq_of_square H hH
    have h0 : (fun t : I => H (0, t)) = fun t : I => ofUnitExp (π / 2 - 2 * π * t.1) := by
      funext t; dsimp [H]; congr 1; simp
    have h1 : (fun t : I => H (1, t)) = fun t : I => ofUnitExp (-2 * π * t.1) := by
      funext t; dsimp [H]; congr 1; simp
    have hs01 : (fun s : I => H (s, 0)) = (fun s : I => H (s, 1)) := by
      funext s; apply Subtype.ext; dsimp [H, ofUnitExp]
      have ha : (1 - s.1) * (π / 2) - 2 * π * 1 = ((1 - s.1) * (π / 2) - 2 * π * 0) - 2 * π := by ring
      rw [ha]
      apply Prod.ext <;> simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    rw [h0, h1, hs01, modb_add_self] at hsq
    exact modb_eq_of_add_eq_zero hsq
  have hrev_ang : edge (fun t : I => ofUnitExp (-2 * π * t.1)) =
      edge (fun t : I => ofUnitExp (2 * π * t.1)) := by
    have hang : Continuous (fun t : I => -2 * π * t.1) := continuous_const.mul continuous_subtype_val
    have hc : Continuous (fun t : I => ofUnitExp (-2 * π * t.1)) :=
      ((Real.continuous_cos.comp hang).prodMk (Real.continuous_sin.comp hang)).subtype_mk _
    rw [edge_rev _ hc]
    congr 1; funext s; apply Subtype.ext; dsimp [ofUnitExp]
    have ha : -2 * π * (1 - s.1) = 2 * π * s.1 - 2 * π := by ring
    rw [ha]; apply Prod.ext <;> simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hsplit_full : edge (fun t : I => ofUnitExp (2 * π * t.1)) =
      edge (fun t : I => ofUnitExp ((1 - t.1) * 0 + t.1 * π)) +
      edge (fun t : I => ofUnitExp (π + t.1 * π)) := by
    have hang : Continuous (fun t : I => 2 * π * t.1) := continuous_const.mul continuous_subtype_val
    have hc : Continuous (fun t : I => ofUnitExp (2 * π * t.1)) :=
      ((Real.continuous_cos.comp hang).prodMk (Real.continuous_sin.comp hang)).subtype_mk _
    have hsp := edge_split _ hc (r := 1 / 2) (by norm_num) (by norm_num)
    rw [hsp]; congr 1
    · congr 1; funext s; dsimp [splitL]; congr 1; ring
    · congr 1; funext t; dsimp [splitR]; congr 1; ring
  have hNZ : edge (fun t : I => ofUnitExp (π / 2 - 2 * π * t.1)) =
      (edge (fun t : I => (⟨segVec (1, 0) (0, 1) t, seg10_ne t⟩ : NZ)) +
       edge (fun t : I => (⟨segVec (0, 1) (-1, 0) t, seg01_ne t⟩ : NZ))) +
      (edge (fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ)) +
       edge (fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ))) := by
    rw [hshift_ang, hrev_ang, hsplit_full, halfFiber_one_eq_semicircle, halfFiber_neg_one_eq_semicircle]
  have hzero : (Submodule.Quotient.mk
      (gen (fun t : I => ofUnitExp (π / 2 - 2 * π * t.1)) +
       ((gen (fun t : I => (⟨segVec (1, 0) (0, 1) t, seg10_ne t⟩ : NZ)) +
         gen (fun t : I => (⟨segVec (0, 1) (-1, 0) t, seg01_ne t⟩ : NZ))) +
        (gen (fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ)) +
         gen (fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ))))) : ModB NZ) = 0 := by
    have h' : edge (fun t : I => ofUnitExp (π / 2 - 2 * π * t.1)) +
        ((edge (fun t : I => (⟨segVec (1, 0) (0, 1) t, seg10_ne t⟩ : NZ)) +
          edge (fun t : I => (⟨segVec (0, 1) (-1, 0) t, seg01_ne t⟩ : NZ))) +
         (edge (fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ)) +
          edge (fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ)))) = 0 := by
      rw [hNZ, modb_add_self]
    simpa [edge, map_add] using h'
  obtain ⟨fSq, fDeg, hinf, hbdry⟩ := exists_inFiber_of_modb_NZ B 0 hzero
  refine ⟨fSq, fDeg, hinf, ?_⟩
  rw [hbdry]
  simp only [map_add, gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hloop : (fun v : NZ => B.push 0 v.1) ∘ (fun t : I => ofUnitExp (π / 2 - 2 * π * t.1)) =
      fun t : I => B.push 0 (deriv C_f4 t) := by
    funext t; dsimp [Function.comp_def]
    rw [hd_eq t, push_smul_pos B (ofUnitExp _).2 (by positivity)]
  rw [hloop]
  simp only [zCh, hfCh, gen, Function.comp_def, neg_neg, segVec]

end Fig4Case2

section Fig3Case1

open Manifold

private noncomputable def uA (t : ℝ) : Plane :=
  (t, (1 / 4) * (1 - Real.cos (2 * π * t)))

private noncomputable def vA (t : ℝ) : Plane :=
  (t, 1 - (1 / 4) * (1 - Real.cos (2 * π * t)))

private lemma hasDerivAt_uA (t : ℝ) :
    HasDerivAt uA (1, (π / 2) * Real.sin (2 * π * t)) t := by
  have harg : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 4) * (1 - Real.cos (2 * π * x)))
      ((π / 2) * Real.sin (2 * π * t)) t := by
    have := (Real.hasDerivAt_cos (2 * π * t)).comp t harg
    exact ((this.const_sub 1).const_mul (1 / 4)).congr_deriv (by ring)
  exact (hasDerivAt_id t).prodMk h2

private lemma hasDerivAt_vA (t : ℝ) :
    HasDerivAt vA (1, -(π / 2) * Real.sin (2 * π * t)) t := by
  have harg : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : HasDerivAt (fun x : ℝ => 1 - (1 / 4) * (1 - Real.cos (2 * π * x)))
      (-(π / 2) * Real.sin (2 * π * t)) t := by
    have := (Real.hasDerivAt_cos (2 * π * t)).comp t harg
    exact (((this.const_sub 1).const_mul (1 / 4)).const_sub 1).congr_deriv (by ring)
  exact (hasDerivAt_id t).prodMk h2

private noncomputable def U1_f3 (s t : ℝ) : Plane := (1 - s) • (t, 0) + s • uA t
private noncomputable def V1_f3 (s t : ℝ) : Plane := (1 - s) • (t, 1) + s • vA t

private lemma hasDerivAt_U1_f3 (s t : ℝ) :
    HasDerivAt (U1_f3 s) (1, s * ((π / 2) * Real.sin (2 * π * t))) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1, 0) : Plane) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  exact ((h1.const_smul (1 - s)).add ((hasDerivAt_uA t).const_smul s)).congr_deriv
    (by ext <;> simp [smul_eq_mul])

private lemma hasDerivAt_V1_f3 (s t : ℝ) :
    HasDerivAt (V1_f3 s) (1, s * (-(π / 2) * Real.sin (2 * π * t))) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x, (1 : ℝ))) ((1, 0) : Plane) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))
  exact ((h1.const_smul (1 - s)).add ((hasDerivAt_vA t).const_smul s)).congr_deriv
    (by ext <;> simp [smul_eq_mul])

private noncomputable def d10 (t : ℝ) : Plane := if t ≤ 1 / 2 then uA t else vA t
private noncomputable def dd10 (t : ℝ) : Plane :=
  if t ≤ 1 / 2 then (1, (π / 2) * Real.sin (2 * π * t)) else (1, -(π / 2) * Real.sin (2 * π * t))

private lemma hasDerivAt_d10 (t : ℝ) : HasDerivAt d10 (dd10 t) t := by
  refine hasDerivAt_piecewise hasDerivAt_uA hasDerivAt_vA ?_ ?_ t
  · simp only [uA, vA]
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.cos_pi]; ext <;> norm_num
  · have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.sin_pi]; ext <;> norm_num

private lemma continuous_d10 : Continuous d10 :=
  Differentiable.continuous (fun t => (hasDerivAt_d10 t).differentiableAt)

private lemma continuous_dd10 : Continuous dd10 :=
  continuous_piecewise (c := 1 / 2) (by fun_prop) (by fun_prop) (by
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.sin_pi]; ext <;> norm_num)

private noncomputable def d20 (t : ℝ) : Plane := if t ≤ 1 / 2 then vA t else uA t
private noncomputable def dd20 (t : ℝ) : Plane :=
  if t ≤ 1 / 2 then (1, -(π / 2) * Real.sin (2 * π * t)) else (1, (π / 2) * Real.sin (2 * π * t))

private lemma hasDerivAt_d20 (t : ℝ) : HasDerivAt d20 (dd20 t) t := by
  refine hasDerivAt_piecewise hasDerivAt_vA hasDerivAt_uA ?_ ?_ t
  · simp only [uA, vA]
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.cos_pi]; ext <;> norm_num
  · have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.sin_pi]; ext <;> norm_num

private lemma continuous_d20 : Continuous d20 :=
  Differentiable.continuous (fun t => (hasDerivAt_d20 t).differentiableAt)

private lemma continuous_dd20 : Continuous dd20 :=
  continuous_piecewise (c := 1 / 2) (by fun_prop) (by fun_prop) (by
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.sin_pi]; ext <;> norm_num)

private noncomputable def xP (t : ℝ) : Plane :=
  ((1 / 2) * Real.sin (π * t), (1 / 2) * (1 + Real.cos (π * t)))

private noncomputable def yP (t : ℝ) : Plane :=
  (1 - (1 / 2) * Real.sin (π * t), (1 / 2) * (1 + Real.cos (π * t)))

private lemma hasDerivAt_xP (t : ℝ) :
    HasDerivAt xP ((π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t)) t := by
  have harg : HasDerivAt (fun x : ℝ => π * x) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2) * Real.sin (π * x))
      ((π / 2) * Real.cos (π * t)) t := by
    have := (Real.hasDerivAt_sin (π * t)).comp t harg
    exact (this.const_mul (1 / 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * (1 + Real.cos (π * x)))
      (-(π / 2) * Real.sin (π * t)) t := by
    have := (Real.hasDerivAt_cos (π * t)).comp t harg
    exact ((this.const_add 1).const_mul (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private lemma hasDerivAt_yP (t : ℝ) :
    HasDerivAt yP (-(π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t)) t := by
  have harg : HasDerivAt (fun x : ℝ => π * x) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h1 : HasDerivAt (fun x : ℝ => 1 - (1 / 2) * Real.sin (π * x))
      (-(π / 2) * Real.cos (π * t)) t := by
    have := (Real.hasDerivAt_sin (π * t)).comp t harg
    exact ((this.const_mul (1 / 2)).const_sub 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * (1 + Real.cos (π * x)))
      (-(π / 2) * Real.sin (π * t)) t := by
    have := (Real.hasDerivAt_cos (π * t)).comp t harg
    exact ((this.const_add 1).const_mul (1 / 2)).congr_deriv (by ring)
  exact h1.prodMk h2

private lemma xP_deriv_ne_zero (t : ℝ) : deriv xP t ≠ 0 := by
  rw [(hasDerivAt_xP t).deriv]
  intro h0
  have ha : (π / 2) * Real.cos (π * t) = 0 := congr_arg Prod.fst h0
  have hb : -(π / 2) * Real.sin (π * t) = 0 := congr_arg Prod.snd h0
  have hcos : Real.cos (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsin : Real.sin (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsq := Real.cos_sq_add_sin_sq (π * t)
  rw [hcos, hsin] at hsq; norm_num at hsq

private lemma yP_deriv_ne_zero (t : ℝ) : deriv yP t ≠ 0 := by
  rw [(hasDerivAt_yP t).deriv]
  intro h0
  have ha : -(π / 2) * Real.cos (π * t) = 0 := congr_arg Prod.fst h0
  have hb : -(π / 2) * Real.sin (π * t) = 0 := congr_arg Prod.snd h0
  have hcos : Real.cos (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsin : Real.sin (π * t) = 0 := by nlinarith [Real.pi_pos]
  have hsq := Real.cos_sq_add_sin_sq (π * t)
  rw [hcos, hsin] at hsq; norm_num at hsq

private noncomputable def d11 (t : ℝ) : Plane := if t ≤ 1 / 2 then yP t else xP t
private noncomputable def dd11 (t : ℝ) : Plane :=
  if t ≤ 1 / 2 then (-(π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t))
  else ((π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t))

private lemma hasDerivAt_d11 (t : ℝ) : HasDerivAt d11 (dd11 t) t := by
  refine hasDerivAt_piecewise hasDerivAt_yP hasDerivAt_xP ?_ ?_ t
  · simp only [xP, yP]
    have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.sin_pi_div_two]; ext <;> norm_num
  · have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.cos_pi_div_two]; ext <;> norm_num

private lemma continuous_d11 : Continuous d11 :=
  Differentiable.continuous (fun t => (hasDerivAt_d11 t).differentiableAt)

private lemma continuous_dd11 : Continuous dd11 :=
  continuous_piecewise (c := 1 / 2) (by fun_prop) (by fun_prop) (by
    have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.cos_pi_div_two]; ext <;> norm_num)

private noncomputable def d21 (t : ℝ) : Plane := if t ≤ 1 / 2 then xP t else yP t
private noncomputable def dd21 (t : ℝ) : Plane :=
  if t ≤ 1 / 2 then ((π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t))
  else (-(π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t))

private lemma hasDerivAt_d21 (t : ℝ) : HasDerivAt d21 (dd21 t) t := by
  refine hasDerivAt_piecewise hasDerivAt_xP hasDerivAt_yP ?_ ?_ t
  · simp only [xP, yP]
    have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.sin_pi_div_two]; ext <;> norm_num
  · have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.cos_pi_div_two]; ext <;> norm_num

private lemma continuous_d21 : Continuous d21 :=
  Differentiable.continuous (fun t => (hasDerivAt_d21 t).differentiableAt)

private lemma continuous_dd21 : Continuous dd21 :=
  continuous_piecewise (c := 1 / 2) (by fun_prop) (by fun_prop) (by
    have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.cos_pi_div_two]; ext <;> norm_num)

private noncomputable def D1_f3 (s t : ℝ) : Plane := (1 - s) • d10 (1 - t) + s • d11 t
private noncomputable def D2_f3 (s t : ℝ) : Plane := (1 - s) • d20 t + s • d21 t

private lemma hasDerivAt_D1_f3 (s t : ℝ) :
    HasDerivAt (D1_f3 s) ((1 - s) • (-dd10 (1 - t)) + s • dd11 t) t := by
  have h1 : HasDerivAt (fun x : ℝ => d10 (1 - x)) (-dd10 (1 - t)) t := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    exact ((hasDerivAt_d10 (1 - t)).scomp t hsub).congr_deriv (neg_one_smul ℝ (dd10 (1 - t)))
  exact (h1.const_smul (1 - s)).add ((hasDerivAt_d11 t).const_smul s)

private lemma hasDerivAt_D2_f3 (s t : ℝ) :
    HasDerivAt (D2_f3 s) ((1 - s) • dd20 t + s • dd21 t) t :=
  ((hasDerivAt_d20 t).const_smul (1 - s)).add ((hasDerivAt_d21 t).const_smul s)

private lemma dd11_fst_nonpos_and_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (dd11 t).1 ≤ 0 ∧ dd11 t ≠ 0 := by
  unfold dd11
  split_ifs with h
  · have hcos : 0 ≤ Real.cos (π * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    refine ⟨by nlinarith [Real.pi_pos], ?_⟩
    rw [← (hasDerivAt_yP t).deriv]; exact yP_deriv_ne_zero t
  · have hcos : Real.cos (π * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    refine ⟨by nlinarith [Real.pi_pos], ?_⟩
    rw [← (hasDerivAt_xP t).deriv]; exact xP_deriv_ne_zero t

private lemma dd21_fst_nonneg_and_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (dd21 t).1 ∧ dd21 t ≠ 0 := by
  unfold dd21
  split_ifs with h
  · have hcos : 0 ≤ Real.cos (π * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    refine ⟨by nlinarith [Real.pi_pos], ?_⟩
    rw [← (hasDerivAt_xP t).deriv]; exact xP_deriv_ne_zero t
  · have hcos : Real.cos (π * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    refine ⟨by nlinarith [Real.pi_pos], ?_⟩
    rw [← (hasDerivAt_yP t).deriv]; exact yP_deriv_ne_zero t

private lemma xP_angle :
    ∀ t ∈ I, unitExp (-π * t) = toC (deriv xP t) / (‖toC (deriv xP t)‖ : ℂ) := by
  intro t _
  rw [(hasDerivAt_xP t).deriv]
  have hpos : 0 < π / 2 := by positivity
  have h1 : toC ((π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t)) =
      ((π / 2 : ℝ) : ℂ) * unitExp (-π * t) := by
    rw [unitExp_eq_cos_sin]
    apply Complex.ext <;> simp [toC, neg_mul]
  have hn : ‖toC ((π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t))‖ = π / 2 := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_unitExp, mul_one]
  rw [hn, h1, mul_div_cancel_left₀ _ (by exact_mod_cast hpos.ne')]

private lemma yP_angle :
    ∀ t ∈ I, unitExp (π + π * t) = toC (deriv yP t) / (‖toC (deriv yP t)‖ : ℂ) := by
  intro t _
  rw [(hasDerivAt_yP t).deriv]
  have hpos : 0 < π / 2 := by positivity
  have h1 : toC (-(π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t)) =
      ((π / 2 : ℝ) : ℂ) * unitExp (π + π * t) := by
    rw [unitExp_eq_cos_sin, add_comm π (π * t)]
    apply Complex.ext <;> simp [toC, Real.cos_add_pi, Real.sin_add_pi]
  have hn : ‖toC (-(π / 2) * Real.cos (π * t), -(π / 2) * Real.sin (π * t))‖ = π / 2 := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_unitExp, mul_one]
  rw [hn, h1, mul_div_cancel_left₀ _ (by exact_mod_cast hpos.ne')]

private lemma fig3_cut1_stage1
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) :
    Cut1 (cLift B.push (U1_f3 1)) (cLift B.push (V1_f3 1))
      (revLift (cLift B.push (D1_f3 0))) (cLift B.push (D2_f3 0)) := by
  have hU : U1_f3 1 = uA := by funext t; simp [U1_f3]
  have hV : V1_f3 1 = vA := by funext t; simp [V1_f3]
  have hD2 : D2_f3 0 = d20 := by funext t; simp [D2_f3]
  have hD1rev : revLift (cLift B.push (D1_f3 0)) = cLift B.push d10 := by
    funext t; dsimp [revLift, revP, cLift]
    have hD10 : D1_f3 0 = fun x => d10 (1 - x) := by funext x; simp [D1_f3]
    rw [hD10]
    have hder : deriv (fun x => d10 (1 - x)) (1 - t.1) = -dd10 t.1 := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 - t.1) := (hasDerivAt_id (1 - t.1)).const_sub 1
      have h : HasDerivAt (fun x => d10 (1 - x)) (-dd10 (1 - (1 - t.1))) (1 - t.1) :=
        ((hasDerivAt_d10 (1 - (1 - t.1))).scomp (1 - t.1) hsub).congr_deriv (neg_one_smul ℝ _)
      rw [sub_sub_cancel] at h
      exact h.deriv
    dsimp only
    rw [sub_sub_cancel, hder, (hasDerivAt_d10 t.1).deriv]
    have hne : dd10 t.1 ≠ 0 := by
      intro h0; have := congr_arg Prod.fst h0; unfold dd10 at this; split_ifs at this <;> norm_num at this
    rw [push_neg B hne, negUM_negUM]
  rw [hU, hV, hD2, hD1rev]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext s; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_d10 _).deriv, (hasDerivAt_uA _).deriv]
    have hle : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) ≤ 1 / 2 := by nlinarith [s.2.2]
    simp only [d10, dd10, if_pos hle]
  · funext t; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_d10 _).deriv, (hasDerivAt_vA _).deriv]
    by_cases ht0 : t.1 = 0
    · have hz : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = 1 / 2 := by rw [ht0]; ring
      rw [hz]; simp only [d10, dd10, if_pos le_rfl, uA, vA]
      have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
      rw [hpi, Real.cos_pi, Real.sin_pi]
      exact congr_arg₂ B.push (by ext <;> norm_num) (by ext <;> norm_num)
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hgt : ¬ ((1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 ≤ 1 / 2) := by linarith
      simp only [d10, dd10, if_neg hgt]
  · funext s; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_d20 _).deriv, (hasDerivAt_vA _).deriv]
    have hle : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) ≤ 1 / 2 := by nlinarith [s.2.2]
    simp only [d20, dd20, if_pos hle]
  · funext t; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_d20 _).deriv, (hasDerivAt_uA _).deriv]
    by_cases ht0 : t.1 = 0
    · have hz : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = 1 / 2 := by rw [ht0]; ring
      rw [hz]; simp only [d20, dd20, if_pos le_rfl, uA, vA]
      have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
      rw [hpi, Real.cos_pi, Real.sin_pi]
      exact congr_arg₂ B.push (by ext <;> norm_num) (by ext <;> norm_num)
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hgt : ¬ ((1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 ≤ 1 / 2) := by linarith
      simp only [d20, dd20, if_neg hgt]

private lemma fig3_cut1_stage3
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) :
    Cut1 (cLift B.push (D1_f3 1)) (cLift B.push (D2_f3 1))
      (cLift B.push yP) (cLift B.push xP) := by
  have h1 : D1_f3 1 = d11 := by funext t; simp [D1_f3]
  have h2 : D2_f3 1 = d21 := by funext t; simp [D2_f3]
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext s; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_yP _).deriv, (hasDerivAt_d11 _).deriv]
    have hle : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) ≤ 1 / 2 := by nlinarith [s.2.2]
    simp only [d11, dd11, if_pos hle]
  · funext t; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_yP _).deriv, (hasDerivAt_d21 _).deriv]
    by_cases ht0 : t.1 = 0
    · have hz : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = 1 / 2 := by rw [ht0]; ring
      rw [hz]; simp only [d21, dd21, if_pos le_rfl, xP, yP]
      have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
      rw [hpi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      exact congr_arg₂ B.push (by ext <;> norm_num) (by ext <;> norm_num)
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hgt : ¬ ((1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 ≤ 1 / 2) := by linarith
      simp only [d21, dd21, if_neg hgt]
  · funext s; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_xP _).deriv, (hasDerivAt_d21 _).deriv]
    have hle : (1 - s.1) * 0 + s.1 * (1 / 2 : ℝ) ≤ 1 / 2 := by nlinarith [s.2.2]
    simp only [d21, dd21, if_pos hle]
  · funext t; dsimp [subP, sp, cLift, half]
    rw [(hasDerivAt_xP _).deriv, (hasDerivAt_d11 _).deriv]
    by_cases ht0 : t.1 = 0
    · have hz : (1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 = 1 / 2 := by rw [ht0]; ring
      rw [hz]; simp only [d11, dd11, if_pos le_rfl, xP, yP]
      have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
      rw [hpi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      exact congr_arg₂ B.push (by ext <;> norm_num) (by ext <;> norm_num)
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hgt : ¬ ((1 - t.1) * (1 / 2 : ℝ) + t.1 * 1 ≤ 1 / 2) := by linarith
      simp only [d11, dd11, if_neg hgt]

private lemma fig3_halfFiber_chain
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) (p : Plane) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ hfSq hfDeg, InFiber (B.φ p) hfSq hfDeg ∧
      bdry2 hfSq hfDeg =
        gen (fun s : I => B.push p (rot2D (d * π * s.1) (1, 0))) + hfCh B.push p d := by
  have hrot_eq : (fun s : I => B.push p (rot2D (d * π * s.1) (1, 0))) =
      fun s : I => B.push p (ofUnitExp (d * π * s.1)).1 := by
    funext s; congr 1; simp [rot2D, ofUnitExp]
  rw [hrot_eq]
  rcases hd with rfl | rfl
  · have hzero : (Submodule.Quotient.mk
        (gen (fun s : I => ofUnitExp (1 * π * s.1)) +
         (gen (fun t : I => (⟨segVec (1, 0) (0, 1) t, seg10_ne t⟩ : NZ)) +
          gen (fun t : I => (⟨segVec (0, 1) (-1, 0) t, seg01_ne t⟩ : NZ)))) : ModB NZ) = 0 := by
      have hsemi : (fun s : I => ofUnitExp (1 * π * s.1)) =
          fun s : I => ofUnitExp ((1 - s.1) * 0 + s.1 * π) := by
        funext s; congr 1; ring
      have h' : edge (fun s : I => ofUnitExp (1 * π * s.1)) +
          (edge (fun t : I => (⟨segVec (1, 0) (0, 1) t, seg10_ne t⟩ : NZ)) +
           edge (fun t : I => (⟨segVec (0, 1) (-1, 0) t, seg01_ne t⟩ : NZ))) = 0 := by
        rw [hsemi, halfFiber_one_eq_semicircle, modb_add_self]
      simpa [edge, map_add] using h'
    obtain ⟨sq, deg, hinf, hbdry⟩ := exists_inFiber_of_modb_NZ B p hzero
    refine ⟨sq, deg, hinf, ?_⟩
    rw [hbdry]
    simp only [map_add, gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hfCh, Function.comp_def, segVec]
  · have hrev : edge (fun s : I => ofUnitExp ((-1) * π * s.1)) =
        edge (fun s : I => ofUnitExp (π + s.1 * π)) := by
      have hc : Continuous (fun s : I => ofUnitExp ((-1) * π * s.1)) :=
        ((Real.continuous_cos.comp (by fun_prop)).prodMk
          (Real.continuous_sin.comp (by fun_prop))).subtype_mk _
      rw [edge_rev _ hc]
      congr 1; funext s; apply Subtype.ext; dsimp [ofUnitExp]
      have ha : (-1 : ℝ) * π * (1 - s.1) = (π + s.1 * π) - 2 * π := by ring
      rw [ha]; apply Prod.ext <;> simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    have hzero : (Submodule.Quotient.mk
        (gen (fun s : I => ofUnitExp ((-1) * π * s.1)) +
         (gen (fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ)) +
          gen (fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ)))) : ModB NZ) = 0 := by
      have h' : edge (fun s : I => ofUnitExp ((-1) * π * s.1)) +
          (edge (fun t : I => (⟨segVec (-1, 0) (0, -1) t, segN10_ne t⟩ : NZ)) +
           edge (fun t : I => (⟨segVec (0, -1) (1, 0) t, seg0N1_ne t⟩ : NZ))) = 0 := by
        rw [hrev, halfFiber_neg_one_eq_semicircle, modb_add_self]
      simpa [edge, map_add] using h'
    obtain ⟨sq, deg, hinf, hbdry⟩ := exists_inFiber_of_modb_NZ B p hzero
    refine ⟨sq, deg, hinf, ?_⟩
    rw [hbdry]
    simp only [map_add, gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hfCh, Function.comp_def, neg_neg, segVec]

private lemma rot2D_ne_zero {θ : ℝ} {v : Plane} (hv : v ≠ 0) : rot2D θ v ≠ 0 := by
  intro h0
  have h1 : v.1 * Real.cos θ - v.2 * Real.sin θ = 0 := congr_arg Prod.fst h0
  have h2 : v.1 * Real.sin θ + v.2 * Real.cos θ = 0 := congr_arg Prod.snd h0
  have hsq : (v.1 * Real.cos θ - v.2 * Real.sin θ) ^ 2 + (v.1 * Real.sin θ + v.2 * Real.cos θ) ^ 2 =
      (v.1 ^ 2 + v.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [h1, h2, Real.cos_sq_add_sin_sq] at hsq
  have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv (Prod.ext hv1 hv2)

private lemma fig3_htSq_valid
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    Continuous (htSq B.push d (D1_f3 0)) ∧
    sqBdry (htSq B.push d (D1_f3 0)) =
      gen (revLift (cLift B.push (D1_f3 0))) + gen (revP (cLift B.push (D1_f3 0))) +
      gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
      gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0))) := by
  have hD10_eq : ∀ t : ℝ, D1_f3 0 (1 - t) = d10 t := fun t => by simp [D1_f3]
  have hD10_der : ∀ t : ℝ, -deriv (D1_f3 0) (1 - t) = dd10 t := fun t => by
    rw [(hasDerivAt_D1_f3 0 (1 - t)).deriv]
    simp
  have hdd_ne : ∀ t : ℝ, dd10 t ≠ 0 := fun t h0 => by
    have := congr_arg Prod.fst h0; unfold dd10 at this; split_ifs at this <;> norm_num at this
  have hfun : htSq B.push d (D1_f3 0) = fun p : I × I =>
      B.push (d10 p.2.1) (rot2D (d * π * p.1.1) (dd10 p.2.1)) := by
    funext p; dsimp [htSq]; rw [hD10_eq, hD10_der]
  have hcont : Continuous (htSq B.push d (D1_f3 0)) := by
    rw [hfun]
    have hc1 : Continuous (fun p : I × I => d10 p.2.1) :=
      continuous_d10.comp (continuous_subtype_val.comp continuous_snd)
    have hc2 : Continuous (fun p : I × I => rot2D (d * π * p.1.1) (dd10 p.2.1)) := by
      unfold rot2D
      have hdd : Continuous (fun p : I × I => dd10 p.2.1) :=
        continuous_dd10.comp (continuous_subtype_val.comp continuous_snd)
      have hang : Continuous (fun p : I × I => d * π * p.1.1) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      exact (((continuous_fst.comp hdd).mul (Real.continuous_cos.comp hang)).sub
        ((continuous_snd.comp hdd).mul (Real.continuous_sin.comp hang))).prodMk
        (((continuous_fst.comp hdd).mul (Real.continuous_sin.comp hang)).add
          ((continuous_snd.comp hdd).mul (Real.continuous_cos.comp hang)))
    exact B.continuous.comp_continuous (hc1.prodMk hc2) (fun p => rot2D_ne_zero (hdd_ne p.2.1))
  refine ⟨hcont, ?_⟩
  have h0 : (fun t : I => htSq B.push d (D1_f3 0) (0, t)) = revLift (cLift B.push (D1_f3 0)) := by
    funext t; rw [hfun]; dsimp [revLift, revP, cLift, rot2D]
    have hpos : D1_f3 0 (1 - t.1) = d10 t.1 := hD10_eq t.1
    have hder : deriv (D1_f3 0) (1 - t.1) = -dd10 t.1 := by
      have := hD10_der t.1; exact neg_eq_iff_eq_neg.mp this
    rw [hpos, hder, push_neg B (hdd_ne t.1), negUM_negUM]
    congr 1; ext <;> simp
  have h1 : (fun t : I => htSq B.push d (D1_f3 0) (1, t)) = revP (cLift B.push (D1_f3 0)) := by
    funext t; rw [hfun]; dsimp [revP, cLift, rot2D]
    have hpos : D1_f3 0 (1 - t.1) = d10 t.1 := hD10_eq t.1
    have hder : deriv (D1_f3 0) (1 - t.1) = -dd10 t.1 := by
      have := hD10_der t.1; exact neg_eq_iff_eq_neg.mp this
    rw [hpos, hder]
    rcases hd with rfl | rfl <;> (congr 1; ext <;> simp)
  have hs0 : (fun s : I => htSq B.push d (D1_f3 0) (s, 0)) =
      fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0)) := by
    funext s; rw [hfun]
    have hd0 : d10 0 = (0, 0) := by simp [d10, uA]
    have hdd0 : dd10 0 = (1, 0) := by simp [dd10]
    simp [hd0, hdd0]
  have hs1 : (fun s : I => htSq B.push d (D1_f3 0) (s, 1)) =
      fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0)) := by
    funext s; rw [hfun]
    have hd1 : d10 1 = (1, 1) := by simp [d10, vA]; norm_num
    have hdd1 : dd10 1 = (1, 0) := by simp [dd10]
    simp [hd1, hdd1]
  unfold sqBdry
  rw [h0, h1, hs0, hs1]
  abel

end Fig3Case1

section SolutionParts

open Bundle

private lemma sol_case2
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) : Case2Spec B := by
  let t1 : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let t2 : I := ⟨2 / 3, by norm_num, by norm_num⟩
  obtain ⟨fSq, fDeg, hf_inf, hf_bdry⟩ := fig4_fiber_chain B
  have hRegU : RegHom U_f4 (0, 0) (1, 0) (1, 0) (1, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => U_f4 p.1 p.2) := by
        unfold U_f4
        exact ((continuous_const.sub continuous_fst).smul (continuous_snd.prodMk continuous_const)).add
          (continuous_fst.smul (continuous_uC.comp continuous_snd))
      exact hc.continuousOn
    · have hder : (fun p : ℝ × ℝ => deriv (U_f4 p.1) p.2) =
          fun p : ℝ × ℝ => (1 - p.1) • ((1, 0) : Plane) + p.1 • duC p.2 :=
        funext fun p => (hasDerivAt_U_f4 p.1 p.2).deriv
      rw [hder]
      exact (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul (continuous_duC.comp continuous_snd))).continuousOn
    · intro s t h0
      have ⟨hge, hne⟩ := duC_fst_nonneg_and_ne_zero t.2.1 t.2.2
      rw [(hasDerivAt_U_f4 s.1 t.1).deriv] at h0
      by_cases hs : s.1 = 1
      · rw [hs] at h0; simp at h0; exact hne h0
      · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs
        have h1 := congr_arg Prod.fst h0; simp [smul_eq_mul] at h1; nlinarith [s.2.1]
    · intro s
      have hu0 : uC 0 = (0, 0) := by simp [uC, u1Arc]
      have hu1 : uC 1 = (1, 0) := by
        simp only [uC, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3), u3Arc]
        ext <;> simp <;> norm_num
      have hdu0 : duC 0 = (3 * π / 8, 0) := by
        simp only [duC, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3), du1Arc]; ext <;> simp [smul_eq_mul] <;> ring
      have hdu1 : duC 1 = (3 * π / 8, 0) := by
        simp only [duC, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3), du3Arc]
        have ha : π / 2 * (3 * (1 : ℝ) - 2) = π / 2 := by ring
        rw [ha]; ext <;> simp [smul_eq_mul] <;> ring
      have hrpos : 0 < (1 - s.1) + s.1 * (3 * π / 8) := by nlinarith [s.2.1, Real.pi_gt_three]
      refine ⟨by simp [U_f4, hu0], by simp only [U_f4, hu1]; ext <;> simp,
        ⟨_, hrpos, by rw [(hasDerivAt_U_f4 s.1 0).deriv, hdu0]; ext <;> simp [smul_eq_mul]⟩,
        ⟨_, hrpos, by rw [(hasDerivAt_U_f4 s.1 1).deriv, hdu1]; ext <;> simp [smul_eq_mul]⟩⟩
  have hRegV : RegHom V_f4 (1, 1) (0, 1) (-1, 0) (-1, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => V_f4 p.1 p.2) := by
        unfold V_f4 vC
        exact ((continuous_const.sub continuous_fst).smul ((continuous_const.sub continuous_snd).prodMk continuous_const)).add
          (continuous_fst.smul (continuous_const.sub (continuous_uC.comp continuous_snd)))
      exact hc.continuousOn
    · have hder : (fun p : ℝ × ℝ => deriv (V_f4 p.1) p.2) =
          fun p : ℝ × ℝ => (1 - p.1) • ((-1, 0) : Plane) + p.1 • (-duC p.2) :=
        funext fun p => (hasDerivAt_V_f4 p.1 p.2).deriv
      rw [hder]
      exact (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul (continuous_neg.comp (continuous_duC.comp continuous_snd)))).continuousOn
    · intro s t h0
      have ⟨hge, hne⟩ := duC_fst_nonneg_and_ne_zero t.2.1 t.2.2
      rw [(hasDerivAt_V_f4 s.1 t.1).deriv] at h0
      by_cases hs : s.1 = 1
      · rw [hs] at h0; simp at h0; exact hne h0
      · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs
        have h1 := congr_arg Prod.fst h0; simp [smul_eq_mul] at h1; nlinarith [s.2.1]
    · intro s
      have hu0 : uC 0 = (0, 0) := by simp [uC, u1Arc]
      have hu1 : uC 1 = (1, 0) := by
        simp only [uC, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3), u3Arc]
        ext <;> simp <;> norm_num
      have hdu0 : duC 0 = (3 * π / 8, 0) := by
        simp only [duC, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3), du1Arc]; ext <;> simp [smul_eq_mul] <;> ring
      have hdu1 : duC 1 = (3 * π / 8, 0) := by
        simp only [duC, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3), du3Arc]
        have ha : π / 2 * (3 * (1 : ℝ) - 2) = π / 2 := by ring
        rw [ha]; ext <;> simp [smul_eq_mul] <;> ring
      have hrpos : 0 < (1 - s.1) + s.1 * (3 * π / 8) := by nlinarith [s.2.1, Real.pi_gt_three]
      refine ⟨by simp only [V_f4, vC, hu0]; ext <;> simp,
        by simp only [V_f4, vC, hu1]; ext <;> simp,
        ⟨_, hrpos, by rw [(hasDerivAt_V_f4 s.1 0).deriv, hdu0]; ext <;> simp [smul_eq_mul]; ring⟩,
        ⟨_, hrpos, by rw [(hasDerivAt_V_f4 s.1 1).deriv, hdu1]; ext <;> simp [smul_eq_mul]; ring⟩⟩
  have h10_ne : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h => by have := congr_arg Prod.fst h; norm_num at this
  have hN10_ne : ((-1 : ℝ), (0 : ℝ)) ≠ 0 := fun h => by have := congr_arg Prod.fst h; norm_num at this
  have ⟨hcU, hbdU⟩ := valid2_liftH_of_regHom B hRegU h10_ne h10_ne
  have ⟨hcV, hbdV⟩ := valid2_liftH_of_regHom B hRegV hN10_ne hN10_ne
  have hc_uL : Continuous (cLift B.push (U_f4 1)) :=
    hcU.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc_vL : Continuous (cLift B.push (V_f4 1)) :=
    hcV.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc_xL : Continuous (cLift B.push xC) := by
    have hfun : cLift B.push xC = fun t : I => B.push (xC t.1) ((π / 4) * Real.cos (π * t.1), (π / 2) * Real.sin (π * t.1)) :=
      funext fun t => by simp [cLift, (hasDerivAt_xC t.1).deriv]
    rw [hfun]
    exact B.continuous.comp_continuous ((by unfold xC; fun_prop : Continuous (fun t : I => xC t.1)).prodMk
      (by fun_prop)) (fun t => by rw [← (hasDerivAt_xC t.1).deriv]; exact xC_deriv_ne_zero t.1)
  have hc_yL : Continuous (cLift B.push yC) := by
    have hfun : cLift B.push yC = fun t : I => B.push (yC t.1) (-(π / 4) * Real.cos (π * t.1), -(π / 2) * Real.sin (π * t.1)) :=
      funext fun t => by simp [cLift, (hasDerivAt_yC t.1).deriv]
    rw [hfun]
    exact B.continuous.comp_continuous ((by unfold yC xC; fun_prop : Continuous (fun t : I => yC t.1)).prodMk
      (by fun_prop)) (fun t => by rw [← (hasDerivAt_yC t.1).deriv]; exact yC_deriv_ne_zero t.1)
  have hc_CL : Continuous (cLift B.push C_f4) := by
    have hfun : cLift B.push C_f4 = fun t : I => B.push (C_f4 t.1) ((π / 2) * Real.sin (2 * π * t.1), (π / 2) * Real.cos (2 * π * t.1)) :=
      funext fun t => by simp [cLift, (hasDerivAt_C_f4 t.1).deriv]
    rw [hfun]
    refine B.continuous.comp_continuous ((by unfold C_f4; fun_prop : Continuous (fun t : I => C_f4 t.1)).prodMk
      (by fun_prop)) (fun t h0 => ?_)
    have ha : (π / 2) * Real.sin (2 * π * t.1) = 0 := congr_arg Prod.fst h0
    have hb : (π / 2) * Real.cos (2 * π * t.1) = 0 := congr_arg Prod.snd h0
    have hsin : Real.sin (2 * π * t.1) = 0 := by nlinarith [Real.pi_pos]
    have hcos : Real.cos (2 * π * t.1) = 0 := by nlinarith [Real.pi_pos]
    have hsq := Real.cos_sq_add_sin_sq (2 * π * t.1)
    rw [hcos, hsin] at hsq; norm_num at hsq
  have hcut := fig4_cut2 B
  have hrecomb := valid2_r2Sq hc_uL hc_vL hc_xL hc_yL hc_CL hcut
  have hrad := fig4_radSq_valid B
  have hU0_old : cLift B.push (U_f4 0) = oldP B.push (0, 0) 1 := by
    funext t; dsimp [cLift, oldP]
    rw [(hasDerivAt_U_f4 0 t.1).deriv]; simp [U_f4]
  have hV0_old : cLift B.push (V_f4 0) = oldP B.push (1, 1) (-1) := by
    funext t; dsimp [cLift, oldP]
    rw [(hasDerivAt_V_f4 0 t.1).deriv]; simp only [V_f4, sub_zero, one_smul, zero_smul, add_zero]
    congr 1; ext <;> simp <;> ring
  have hxL0 : cLift B.push xC 0 = B.push (0, 0) (1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_xC 0).deriv]
    have hpos : xC 0 = (0, 0) := by simp [xC]
    have hder : ((π / 4) * Real.cos (π * 0), (π / 2) * Real.sin (π * 0)) = (π / 4) • ((1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B h10_ne (by positivity)]
  have hxL1 : cLift B.push xC 1 = B.push (0, 1) (-1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_xC 1).deriv]
    have hpos : xC 1 = (0, 1) := by simp [xC]; norm_num
    have hder : ((π / 4) * Real.cos (π * 1), (π / 2) * Real.sin (π * 1)) = (π / 4) • ((-1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B hN10_ne (by positivity)]
  have hyL0 : cLift B.push yC 0 = B.push (1, 1) (-1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_yC 0).deriv]
    have hpos : yC 0 = (1, 1) := by simp [yC, xC]
    have hder : (-(π / 4) * Real.cos (π * 0), -(π / 2) * Real.sin (π * 0)) = (π / 4) • ((-1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B hN10_ne (by positivity)]
  have hyL1 : cLift B.push yC 1 = B.push (1, 0) (1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_yC 1).deriv]
    have hpos : yC 1 = (1, 0) := by simp [yC, xC]; norm_num
    have hder : (-(π / 4) * Real.cos (π * 1), -(π / 2) * Real.sin (π * 1)) = (π / 4) • ((1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B h10_ne (by positivity)]
  refine ⟨U_f4, V_f4, xC, yC, C_f4, t1, t2, fSq, fDeg, hRegU, hRegV,
    fun t => ⟨by simp [U_f4], by simp [V_f4]⟩,
    by show (0 : ℝ) < 1 / 3; norm_num, by show (1 / 3 : ℝ) < 2 / 3; norm_num, by show (2 / 3 : ℝ) < 1; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcut, hrecomb, hrad, hf_inf, hf_bdry, ?_⟩
  · -- U_f4 1 t1 ≠ U_f4 1 t2
    have h1 : U_f4 1 t1 = (1 / 4, 1 / 2) := by
      simp only [U_f4, t1, sub_self, zero_smul, one_smul, zero_add, uC, if_pos le_rfl, u1Arc]
      have ha : (3 : ℝ) * (1 / 3) = 1 := by norm_num
      rw [ha]; ext <;> simp <;> norm_num
    have h2 : U_f4 1 t2 = (3 / 4, 1 / 2) := by
      simp only [U_f4, t2, sub_self, zero_smul, one_smul, zero_add, uC,
        if_neg (by norm_num : ¬ (2 / 3 : ℝ) ≤ 1 / 3), if_pos le_rfl, cTopArc]
      have ha : (3 : ℝ) * (2 / 3) - 1 = 1 := by norm_num
      rw [ha]; ext <;> simp <;> norm_num
    rw [h1, h2]; intro h; have := congr_arg Prod.fst h; norm_num at this
  · -- uL t1 = vL t2
    have h1 := congr_fun hcut.1 1
    have h2 := congr_fun hcut.2.1 0
    dsimp [subP, sp, half] at h1 h2
    have h1' : cLift B.push xC half = cLift B.push (U_f4 1) t1 := by
      simpa [half, t1] using h1
    have h2' : cLift B.push xC half = cLift B.push (V_f4 1) t2 := by
      simpa [half, t2] using h2
    exact h1'.symm.trans h2'
  · -- uL t2 = vL t1
    have h1 := congr_fun hcut.2.2.1 1
    have h2 := congr_fun hcut.2.2.2.1 0
    dsimp [subP, sp, half] at h1 h2
    have h1' : cLift B.push yC half = cLift B.push (V_f4 1) t1 := by
      simpa [half, t1] using h1
    have h2' : cLift B.push yC half = cLift B.push (U_f4 1) t2 := by
      simpa [half, t2] using h2
    exact h2'.symm.trans h1'
  · -- SmallCirc C_f4
    refine ⟨by unfold C_f4; fun_prop, ?_, by simp [C_f4],
      by rw [(hasDerivAt_C_f4 1).deriv, (hasDerivAt_C_f4 0).deriv]; simp, ?_⟩
    · intro s hs t ht heq
      have h1 : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
        have := congr_arg Prod.fst heq; simp [C_f4] at this; linarith
      have h2 : Real.sin (2 * π * s) = Real.sin (2 * π * t) := by
        have := congr_arg Prod.snd heq; simp [C_f4] at this; linarith
      have hexp : unitExp (2 * π * s) = unitExp (2 * π * t) := by
        rw [unitExp_eq_cos_sin, unitExp_eq_cos_sin]; apply Complex.ext <;> simp [h1, h2]
      obtain ⟨k, hk⟩ := (unitExp_eq_unitExp_iff _ _).mp hexp
      have hks : s - t = k := by nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have hlt1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < k)
        have hlt2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hs.2, ht.1] : (k : ℝ) < 1)
        omega
      rw [hk0] at hks; simp at hks; linarith
    · intro t
      have hne : deriv C_f4 t.1 ≠ 0 := by
        intro h0; rw [(hasDerivAt_C_f4 t.1).deriv] at h0
        have ha : (π / 2) * Real.sin (2 * π * t.1) = 0 := congr_arg Prod.fst h0
        have hb : (π / 2) * Real.cos (2 * π * t.1) = 0 := congr_arg Prod.snd h0
        have hsin : Real.sin (2 * π * t.1) = 0 := by nlinarith [Real.pi_pos]
        have hcos : Real.cos (2 * π * t.1) = 0 := by nlinarith [Real.pi_pos]
        have hsq := Real.cos_sq_add_sin_sq (2 * π * t.1)
        rw [hcos, hsin] at hsq; norm_num at hsq
      have hc := Real.cos_le_one (2 * π * t.1); have hc' := Real.neg_one_le_cos (2 * π * t.1)
      have hs := Real.sin_le_one (2 * π * t.1); have hs' := Real.neg_one_le_sin (2 * π * t.1)
      simp only [C_f4]
      exact ⟨hne, by linarith, by linarith, by linarith, by linarith⟩
  · -- Arc xC
    refine ⟨by unfold xC; fun_prop, ?_, fun t => xC_deriv_ne_zero t.1, by simp [xC], by simp [xC]; norm_num⟩
    intro s hs t ht heq
    have hcos : Real.cos (π * s) = Real.cos (π * t) := by
      have := congr_arg Prod.snd heq; simp [xC] at this; linarith
    have hpi := Real.strictAntiOn_cos.injOn
      ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩ hcos
    nlinarith [Real.pi_pos]
  · -- Arc yC
    refine ⟨by unfold yC xC; fun_prop, ?_, fun t => yC_deriv_ne_zero t.1, by simp [yC, xC], by simp [yC, xC]; norm_num⟩
    intro s hs t ht heq
    have hcos : Real.cos (π * s) = Real.cos (π * t) := by
      have := congr_arg Prod.snd heq; simp [yC, xC] at this; linarith
    have hpi := Real.strictAntiOn_cos.injOn
      ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩ hcos
    nlinarith [Real.pi_pos]
  · -- Disjoint xC yC
    rw [Set.disjoint_left]
    rintro p ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have h1 := congr_arg Prod.fst heq
    simp only [xC, yC, Prod.fst_sub] at h1
    linarith [Real.sin_le_one (π * s), Real.sin_le_one (π * t)]
  · -- Arbitrary bridges x, y
    intro x y _
    obtain ⟨θxC, hθxCc, hθxC0, hθxC1, hθxCe⟩ := xC_angle
    obtain ⟨θx, hθxc, hθx0, hθx1, hθxe⟩ := bridge_angle_pi x
    obtain ⟨θyC, hθyCc, hθyC0, hθyC1, hθyCe⟩ := yC_angle
    obtain ⟨θy, hθyc, hθy0, hθy1, hθye⟩ := bridge_angle_neg y
    obtain ⟨Hx, hHx⟩ := homotopyRel_of_angle B
      (by unfold xC; fun_prop : Continuous xC).continuousOn x.smooth.continuous.continuousOn
      (fun t => xC_deriv_ne_zero t.1) x.regular
      (by rw [x.start]; simp [xC]) (by rw [x.finish]; simp [xC]; norm_num)
      hθxCc hθxc (by rw [hθxC0, hθx0]) (by rw [hθxC1, hθx1])
      (fun t => hθxCe t.1 t.2) (fun t => hθxe t.1 t.2)
    obtain ⟨Hy, hHy⟩ := homotopyRel_of_angle B
      (by unfold yC xC; fun_prop : Continuous yC).continuousOn y.smooth.continuous.continuousOn
      (fun t => yC_deriv_ne_zero t.1) y.regular
      (by rw [y.start]; simp [yC, xC]) (by rw [y.finish]; simp [yC, xC]; norm_num)
      hθyCc hθyc (by rw [hθyC0, hθy0]) (by rw [hθyC1, hθy1])
      (fun t => hθyCe t.1 t.2) (fun t => hθye t.1 t.2)
    have hUV : Valid2 [liftH B.push U_f4, liftH B.push V_f4] []
        (gen (oldP B.push (0, 0) 1) + gen (cLift B.push (U_f4 1)) +
         gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) +
         (gen (oldP B.push (1, 1) (-1)) + gen (cLift B.push (V_f4 1)) +
          gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (0, 1) (-1, 0)))) := by
      refine ⟨fun H hH => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl; exact hcU; exact hcV
      · simp only [bdry2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hbdU, hbdV, hU0_old, hV0_old]
    have hHxy : Valid2 [Hx, Hy] []
        (gen (cLift B.push xC) + gen (cLift B.push x.γ) +
         gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (0, 1) (-1, 0)) +
         (gen (cLift B.push yC) + gen (cLift B.push y.γ) +
          gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)))) := by
      refine ⟨fun H hH => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl; exact hHx.1; exact hHy.1
      · simp only [bdry2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          sqBdry_homRel hHx, sqBdry_homRel hHy, hxL0, hxL1, hyL0, hyL1]
    have hfVal : Valid2 fSq fDeg (gen (fun t : I => B.push 0 (deriv C_f4 t)) + zCh B.push) :=
      ⟨fun H hH => (hf_inf.1 H hH).1, hf_bdry⟩
    have htot_raw := valid2_append (valid2_append (valid2_append (valid2_append hUV hrecomb) hrad) hfVal) hHxy
    have hdeg_eq : ([] ++ [cLift B.push xC 1, cLift B.push yC 1, cLift B.push C_f4 1]) ++ [] ++ fDeg ++ [] =
        [cLift B.push xC 1, cLift B.push yC 1, cLift B.push C_f4 1] ++ fDeg := by simp
    rw [hdeg_eq] at htot_raw
    have htot : Valid2
        ([liftH B.push U_f4, liftH B.push V_f4] ++
         r2Sq (cLift B.push (U_f4 1)) (cLift B.push (V_f4 1)) (cLift B.push xC) (cLift B.push yC)
           (cLift B.push C_f4) t1 t2 ++
         [radSq B.push C_f4] ++ fSq ++ [Hx, Hy])
        ([cLift B.push xC 1, cLift B.push yC 1, cLift B.push C_f4 1] ++ fDeg)
        (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
         gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push) := by
      refine ⟨htot_raw.1, ?_⟩
      rw [htot_raw.2]
      have c1 : gen (cLift B.push (U_f4 1)) + gen (cLift B.push (U_f4 1)) = 0 := chains_add_self _
      have c2 : gen (cLift B.push (V_f4 1)) + gen (cLift B.push (V_f4 1)) = 0 := chains_add_self _
      have c3 : gen (cLift B.push xC) + gen (cLift B.push xC) = 0 := chains_add_self _
      have c4 : gen (cLift B.push yC) + gen (cLift B.push yC) = 0 := chains_add_self _
      have c5 : gen (cLift B.push C_f4) + gen (cLift B.push C_f4) = 0 := chains_add_self _
      have c6 : gen (fun t : I => B.push 0 (deriv C_f4 t)) + gen (fun t : I => B.push 0 (deriv C_f4 t)) = 0 :=
        chains_add_self _
      have c7 : gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (0, 0) (1, 0)) = 0 :=
        chains_add_self _
      have c8 : gen (fun _ : I => B.push (1, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) = 0 :=
        chains_add_self _
      have c9 : gen (fun _ : I => B.push (0, 1) (-1, 0)) + gen (fun _ : I => B.push (0, 1) (-1, 0)) = 0 :=
        chains_add_self _
      have c10 : gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 1) (-1, 0)) = 0 :=
        chains_add_self _
      have hre :
          (gen (oldP B.push (0, 0) 1) + gen (cLift B.push (U_f4 1)) +
           gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) +
           (gen (oldP B.push (1, 1) (-1)) + gen (cLift B.push (V_f4 1)) +
            gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (0, 1) (-1, 0))) +
           (gen (cLift B.push (U_f4 1)) + gen (cLift B.push (V_f4 1)) +
            gen (cLift B.push xC) + gen (cLift B.push yC) + gen (cLift B.push C_f4)) +
           (gen (cLift B.push C_f4) + gen (fun t : I => B.push 0 (deriv C_f4 t))) +
           (gen (fun t : I => B.push 0 (deriv C_f4 t)) + zCh B.push) +
           (gen (cLift B.push xC) + gen (cLift B.push x.γ) +
            gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (0, 1) (-1, 0)) +
            (gen (cLift B.push yC) + gen (cLift B.push y.γ) +
             gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0))))) =
          (gen (cLift B.push (U_f4 1)) + gen (cLift B.push (U_f4 1))) +
          (gen (cLift B.push (V_f4 1)) + gen (cLift B.push (V_f4 1))) +
          (gen (cLift B.push xC) + gen (cLift B.push xC)) +
          (gen (cLift B.push yC) + gen (cLift B.push yC)) +
          (gen (cLift B.push C_f4) + gen (cLift B.push C_f4)) +
          (gen (fun t : I => B.push 0 (deriv C_f4 t)) + gen (fun t : I => B.push 0 (deriv C_f4 t))) +
          (gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (0, 0) (1, 0))) +
          (gen (fun _ : I => B.push (1, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0))) +
          (gen (fun _ : I => B.push (0, 1) (-1, 0)) + gen (fun _ : I => B.push (0, 1) (-1, 0))) +
          (gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 1) (-1, 0))) +
          (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
           gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push) := by abel
      rw [hre, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]; simp
    refine ⟨Hx, Hy, hHx, hHy, htot, ?_, ?_, ?_, ?_⟩
    · -- ModB equality
      have hz := valid2_modb_zero htot
      have hz' : (old B.push (0, 0) 1 + old B.push (1, 1) (-1)) +
          (lifted B.push x + lifted B.push y + fiberZ B.push) = 0 := by
        have : (Submodule.Quotient.mk (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
            gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push) : ModB (UM M)) = 0 := hz
        simpa [old, lifted, fiberZ, edge, map_add, add_assoc] using this
      exact modb_eq_of_add_eq_zero hz'
    · -- Global merge
      intro e₁ e₂ _ _ _ _
      rw [htot.2]
      have h1 : gen e₁ + gen e₁ = 0 := chains_add_self _
      have h2 : gen e₂ + gen e₂ = 0 := chains_add_self _
      calc gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
            gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push
          = (gen e₁ + gen e₁) + (gen e₂ + gen e₂) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
             gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push) := by rw [h1, h2]; simp
        _ = (gen (oldP B.push (0, 0) 1) + gen e₁) + (gen (oldP B.push (1, 1) (-1)) + gen e₂) +
            (gen (cLift B.push x.γ) + gen e₂ + gen (cLift B.push y.γ) + gen e₁) + zCh B.push := by abel
    · -- Global split
      intro e₁ e₂ _ _ _ _
      rw [htot.2]
      have h1 : gen e₁ + gen e₁ = 0 := chains_add_self _
      have h2 : gen e₂ + gen e₂ = 0 := chains_add_self _
      calc gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
            gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push
          = (gen e₁ + gen e₁) + (gen e₂ + gen e₂) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
             gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push) := by rw [h1, h2]; simp
        _ = (gen (oldP B.push (0, 0) 1) + gen e₁ + gen (oldP B.push (1, 1) (-1)) + gen e₂) +
            (gen (cLift B.push x.γ) + gen e₂) + (gen (cLift B.push y.γ) + gen e₁) + zCh B.push := by abel
    · -- Global Case 1B parallel 2-to-1 merge
      intro R e₁ e₂ he₂ _ _ he20 he21
      have hvp_cont : Continuous (oldP B.push (0, 1) 1) := by
        unfold oldP
        exact B.continuous.comp_continuous
          ((continuous_const.add ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)).prodMk
            continuous_const) (fun _ => h10_ne)
      have hvp0 : oldP B.push (0, 1) 1 0 = e₂ 1 := by
        rw [he21]; dsimp [oldP]; congr 1; ext <;> simp
      have hvp1 : oldP B.push (0, 1) 1 1 = e₂ 0 := by
        rw [he20]; dsimp [oldP]; congr 1; ext <;> simp
      have hrev := valid2_rev2Sq R hvp_cont he₂ hvp0 hvp1
      rw [revLift_oldP_01 B] at hrev
      have hcomb := valid2_append hrev htot
      rw [List.nil_append] at hcomb
      refine ⟨hcomb.1, ?_⟩
      rw [hcomb.2]
      have h1 : gen e₁ + gen e₁ = 0 := chains_add_self _
      have hv_self : gen (oldP B.push (1, 1) (-1)) + gen (oldP B.push (1, 1) (-1)) = 0 := chains_add_self _
      calc (gen (oldP B.push (0, 1) 1) + gen e₂ + gen (oldP B.push (1, 1) (-1)) + gen (revLift e₂)) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (1, 1) (-1)) +
             gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + zCh B.push)
          = (gen (oldP B.push (1, 1) (-1)) + gen (oldP B.push (1, 1) (-1))) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) + gen e₂ +
             gen (cLift B.push x.γ) + gen (revLift e₂) + gen (cLift B.push y.γ) + zCh B.push) := by abel
        _ = (gen e₁ + gen e₁) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) + gen e₂ +
             gen (cLift B.push x.γ) + gen (revLift e₂) + gen (cLift B.push y.γ) + zCh B.push) := by
              rw [hv_self, h1]
        _ = (gen (oldP B.push (0, 0) 1) + gen e₁) + (gen (oldP B.push (0, 1) 1) + gen e₂) +
            (gen (cLift B.push x.γ) + gen (revLift e₂) + gen (cLift B.push y.γ) + gen e₁) + zCh B.push := by abel

private lemma sol_case1
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
    (B : BandChart M) : Case1Spec B := by
  have h10_ne : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h => by have := congr_arg Prod.fst h; norm_num at this
  have hN10_ne : ((-1 : ℝ), (0 : ℝ)) ≠ 0 := fun h => by have := congr_arg Prod.fst h; norm_num at this
  have hRegU1 : RegHom U1_f3 (0, 0) (1, 0) (1, 0) (1, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => U1_f3 p.1 p.2) := by unfold U1_f3 uA; fun_prop
      exact hc.continuousOn
    · have hder : (fun p : ℝ × ℝ => deriv (U1_f3 p.1) p.2) =
          fun p : ℝ × ℝ => (1, p.1 * ((π / 2) * Real.sin (2 * π * p.2))) :=
        funext fun p => (hasDerivAt_U1_f3 p.1 p.2).deriv
      rw [hder]; exact (by fun_prop : Continuous _).continuousOn
    · intro s t h0
      rw [(hasDerivAt_U1_f3 s.1 t.1).deriv] at h0
      have := congr_arg Prod.fst h0; norm_num at this
    · intro s
      refine ⟨by simp [U1_f3, uA], by simp [U1_f3, uA],
        ⟨1, one_pos, by rw [(hasDerivAt_U1_f3 s.1 0).deriv]; simp⟩,
        ⟨1, one_pos, by rw [(hasDerivAt_U1_f3 s.1 1).deriv]; simp⟩⟩
  have hRegV1 : RegHom V1_f3 (0, 1) (1, 1) (1, 0) (1, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => V1_f3 p.1 p.2) := by unfold V1_f3 vA; fun_prop
      exact hc.continuousOn
    · have hder : (fun p : ℝ × ℝ => deriv (V1_f3 p.1) p.2) =
          fun p : ℝ × ℝ => (1, p.1 * (-(π / 2) * Real.sin (2 * π * p.2))) :=
        funext fun p => (hasDerivAt_V1_f3 p.1 p.2).deriv
      rw [hder]; exact (by fun_prop : Continuous _).continuousOn
    · intro s t h0
      rw [(hasDerivAt_V1_f3 s.1 t.1).deriv] at h0
      have := congr_arg Prod.fst h0; norm_num at this
    · intro s
      refine ⟨by simp [V1_f3, vA], by simp [V1_f3, vA],
        ⟨1, one_pos, by rw [(hasDerivAt_V1_f3 s.1 0).deriv]; simp⟩,
        ⟨1, one_pos, by rw [(hasDerivAt_V1_f3 s.1 1).deriv]; simp⟩⟩
  have hRegD1 : RegHom D1_f3 (1, 1) (0, 0) (-1, 0) (-1, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => D1_f3 p.1 p.2) := by
        unfold D1_f3
        exact ((continuous_const.sub continuous_fst).smul
          (continuous_d10.comp (continuous_const.sub continuous_snd))).add
          (continuous_fst.smul (continuous_d11.comp continuous_snd))
      exact hc.continuousOn
    · have hder : (fun p : ℝ × ℝ => deriv (D1_f3 p.1) p.2) =
          fun p : ℝ × ℝ => (1 - p.1) • (-dd10 (1 - p.2)) + p.1 • dd11 p.2 :=
        funext fun p => (hasDerivAt_D1_f3 p.1 p.2).deriv
      rw [hder]
      exact (((continuous_const.sub continuous_fst).smul
        (continuous_neg.comp (continuous_dd10.comp (continuous_const.sub continuous_snd)))).add
        (continuous_fst.smul (continuous_dd11.comp continuous_snd))).continuousOn
    · intro s t h0
      have ⟨h1le, h1ne⟩ := dd11_fst_nonpos_and_ne_zero t.2.1 t.2.2
      rw [(hasDerivAt_D1_f3 s.1 t.1).deriv] at h0
      have hd10fst : (dd10 (1 - t.1)).1 = 1 := by unfold dd10; split_ifs <;> rfl
      by_cases hs : s.1 = 1
      · rw [hs] at h0; simp at h0; exact h1ne h0
      · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs
        have h1 := congr_arg Prod.fst h0; simp [smul_eq_mul, hd10fst] at h1; nlinarith [s.2.1]
    · intro s
      have hd10_1 : d10 1 = (1, 1) := by simp [d10, vA]; norm_num
      have hd10_0 : d10 0 = (0, 0) := by simp [d10, uA]
      have hd11_0 : d11 0 = (1, 1) := by simp [d11, yP]; norm_num
      have hd11_1 : d11 1 = (0, 0) := by simp [d11, xP]; norm_num
      have hdd10_1 : dd10 1 = (1, 0) := by simp [dd10]
      have hdd10_0 : dd10 0 = (1, 0) := by simp [dd10]
      have hdd11_0 : dd11 0 = (-(π / 2), 0) := by simp [dd11]
      have hdd11_1 : dd11 1 = (-(π / 2), 0) := by simp [dd11]; norm_num
      have hrpos : 0 < (1 - s.1) + s.1 * (π / 2) := by nlinarith [s.2.1, Real.pi_gt_three]
      refine ⟨by simp only [D1_f3, sub_zero, hd10_1, hd11_0]; ext <;> simp,
        by simp only [D1_f3, sub_self, hd10_0, hd11_1]; ext <;> simp,
        ⟨_, hrpos, by rw [(hasDerivAt_D1_f3 s.1 0).deriv, sub_zero, hdd10_1, hdd11_0]; ext <;> simp [smul_eq_mul]; ring⟩,
        ⟨_, hrpos, by rw [(hasDerivAt_D1_f3 s.1 1).deriv, sub_self, hdd10_0, hdd11_1]; ext <;> simp [smul_eq_mul]; ring⟩⟩
  have hRegD2 : RegHom D2_f3 (0, 1) (1, 0) (1, 0) (1, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => D2_f3 p.1 p.2) := by
        unfold D2_f3
        exact ((continuous_const.sub continuous_fst).smul (continuous_d20.comp continuous_snd)).add
          (continuous_fst.smul (continuous_d21.comp continuous_snd))
      exact hc.continuousOn
    · have hder : (fun p : ℝ × ℝ => deriv (D2_f3 p.1) p.2) =
          fun p : ℝ × ℝ => (1 - p.1) • dd20 p.2 + p.1 • dd21 p.2 :=
        funext fun p => (hasDerivAt_D2_f3 p.1 p.2).deriv
      rw [hder]
      exact (((continuous_const.sub continuous_fst).smul (continuous_dd20.comp continuous_snd)).add
        (continuous_fst.smul (continuous_dd21.comp continuous_snd))).continuousOn
    · intro s t h0
      have ⟨h2ge, h2ne⟩ := dd21_fst_nonneg_and_ne_zero t.2.1 t.2.2
      rw [(hasDerivAt_D2_f3 s.1 t.1).deriv] at h0
      have hd20fst : (dd20 t.1).1 = 1 := by unfold dd20; split_ifs <;> rfl
      by_cases hs : s.1 = 1
      · rw [hs] at h0; simp at h0; exact h2ne h0
      · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs
        have h1 := congr_arg Prod.fst h0; simp [smul_eq_mul, hd20fst] at h1; nlinarith [s.2.1]
    · intro s
      have hd20_0 : d20 0 = (0, 1) := by simp [d20, vA]
      have hd20_1 : d20 1 = (1, 0) := by simp [d20, uA]; norm_num
      have hd21_0 : d21 0 = (0, 1) := by simp [d21, xP]; norm_num
      have hd21_1 : d21 1 = (1, 0) := by simp [d21, yP]; norm_num
      have hdd20_0 : dd20 0 = (1, 0) := by simp [dd20]
      have hdd20_1 : dd20 1 = (1, 0) := by simp [dd20]
      have hdd21_0 : dd21 0 = (π / 2, 0) := by simp [dd21]
      have hdd21_1 : dd21 1 = (π / 2, 0) := by simp [dd21]; norm_num
      have hrpos : 0 < (1 - s.1) + s.1 * (π / 2) := by nlinarith [s.2.1, Real.pi_gt_three]
      refine ⟨by simp only [D2_f3, hd20_0, hd21_0]; ext <;> simp,
        by simp only [D2_f3, hd20_1, hd21_1]; ext <;> simp,
        ⟨(1 - s.1) + s.1 * (π / 2), hrpos, by rw [(hasDerivAt_D2_f3 s.1 0).deriv, hdd20_0, hdd21_0]; ext <;> simp [smul_eq_mul]⟩,
        ⟨(1 - s.1) + s.1 * (π / 2), hrpos, by rw [(hasDerivAt_D2_f3 s.1 1).deriv, hdd20_1, hdd21_1]; ext <;> simp [smul_eq_mul]⟩⟩
  have ⟨hcU1, hbdU1⟩ := valid2_liftH_of_regHom B hRegU1 h10_ne h10_ne
  have ⟨hcV1, hbdV1⟩ := valid2_liftH_of_regHom B hRegV1 h10_ne h10_ne
  have ⟨hcD1, hbdD1⟩ := valid2_liftH_of_regHom B hRegD1 hN10_ne hN10_ne
  have ⟨hcD2, hbdD2⟩ := valid2_liftH_of_regHom B hRegD2 h10_ne h10_ne
  have hc_u1 : Continuous (cLift B.push (U1_f3 1)) :=
    hcU1.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc_v1 : Continuous (cLift B.push (V1_f3 1)) :=
    hcV1.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc_D10 : Continuous (cLift B.push (D1_f3 0)) :=
    hcD1.comp ((continuous_const (y := (0 : I))).prodMk continuous_id)
  have hc_D20 : Continuous (cLift B.push (D2_f3 0)) :=
    hcD2.comp ((continuous_const (y := (0 : I))).prodMk continuous_id)
  have hc_D11 : Continuous (cLift B.push (D1_f3 1)) :=
    hcD1.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc_D21 : Continuous (cLift B.push (D2_f3 1)) :=
    hcD2.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc_d1 : Continuous (revLift (cLift B.push (D1_f3 0))) := by
    have hD1rev : revLift (cLift B.push (D1_f3 0)) = fun t : I => B.push (d10 t.1) (dd10 t.1) := by
      funext t; dsimp [revLift, revP, cLift]
      have hpos : D1_f3 0 (1 - t.1) = d10 t.1 := by simp [D1_f3]
      have hder : deriv (D1_f3 0) (1 - t.1) = -dd10 t.1 := by rw [(hasDerivAt_D1_f3 0 (1 - t.1)).deriv]; simp
      have hne : dd10 t.1 ≠ 0 := fun h0 => by
        have := congr_arg Prod.fst h0; unfold dd10 at this; split_ifs at this <;> norm_num at this
      rw [hpos, hder, push_neg B hne, negUM_negUM]
    rw [hD1rev]
    exact B.continuous.comp_continuous ((continuous_d10.comp continuous_subtype_val).prodMk
      (continuous_dd10.comp continuous_subtype_val)) (fun t h0 => by
        dsimp only [Function.comp_apply] at h0
        have := congr_arg Prod.fst h0; unfold dd10 at this; split_ifs at this <;> norm_num at this)
  have hc_xP : Continuous (cLift B.push xP) := by
    have hfun : cLift B.push xP = fun t : I => B.push (xP t.1) ((π / 2) * Real.cos (π * t.1), -(π / 2) * Real.sin (π * t.1)) :=
      funext fun t => by simp [cLift, (hasDerivAt_xP t.1).deriv]
    rw [hfun]
    exact B.continuous.comp_continuous ((by unfold xP; fun_prop : Continuous (fun t : I => xP t.1)).prodMk
      (by fun_prop)) (fun t => by rw [← (hasDerivAt_xP t.1).deriv]; exact xP_deriv_ne_zero t.1)
  have hc_yP : Continuous (cLift B.push yP) := by
    have hfun : cLift B.push yP = fun t : I => B.push (yP t.1) (-(π / 2) * Real.cos (π * t.1), -(π / 2) * Real.sin (π * t.1)) :=
      funext fun t => by simp [cLift, (hasDerivAt_yP t.1).deriv]
    rw [hfun]
    exact B.continuous.comp_continuous ((by unfold yP; fun_prop : Continuous (fun t : I => yP t.1)).prodMk
      (by fun_prop)) (fun t => by rw [← (hasDerivAt_yP t.1).deriv]; exact yP_deriv_ne_zero t.1)
  have hcut1 := fig3_cut1_stage1 B
  have hcut3 := fig3_cut1_stage3 B
  have hrec1 := valid2_r1Sq hc_u1 hc_v1 hc_d1 hc_D20 hcut1
  have hrec3 := valid2_r1Sq hc_D11 hc_D21 hc_yP hc_xP hcut3
  have hU10_old : cLift B.push (U1_f3 0) = oldP B.push (0, 0) 1 := by
    funext t; dsimp [cLift, oldP]; rw [(hasDerivAt_U1_f3 0 t.1).deriv]; simp [U1_f3]
  have hV10_old : cLift B.push (V1_f3 0) = oldP B.push (0, 1) 1 := by
    funext t; dsimp [cLift, oldP]; rw [(hasDerivAt_V1_f3 0 t.1).deriv]; simp [V1_f3]
  have hxP0 : cLift B.push xP 0 = B.push (0, 1) (1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_xP 0).deriv]
    have hpos : xP 0 = (0, 1) := by simp [xP]; norm_num
    have hder : ((π / 2) * Real.cos (π * 0), -(π / 2) * Real.sin (π * 0)) = (π / 2) • ((1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B h10_ne (by positivity)]
  have hxP1 : cLift B.push xP 1 = B.push (0, 0) (-1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_xP 1).deriv]
    have hpos : xP 1 = (0, 0) := by simp [xP]
    have hder : ((π / 2) * Real.cos (π * 1), -(π / 2) * Real.sin (π * 1)) = (π / 2) • ((-1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B hN10_ne (by positivity)]
  have hyP0 : cLift B.push yP 0 = B.push (1, 1) (-1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_yP 0).deriv]
    have hpos : yP 0 = (1, 1) := by simp [yP]; norm_num
    have hder : (-(π / 2) * Real.cos (π * 0), -(π / 2) * Real.sin (π * 0)) = (π / 2) • ((-1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B hN10_ne (by positivity)]
  have hyP1 : cLift B.push yP 1 = B.push (1, 0) (1, 0) := by
    dsimp [cLift]; rw [(hasDerivAt_yP 1).deriv]
    have hpos : yP 1 = (1, 0) := by simp [yP]
    have hder : (-(π / 2) * Real.cos (π * 1), -(π / 2) * Real.sin (π * 1)) = (π / 2) • ((1, 0) : Plane) := by
      ext <;> simp [smul_eq_mul]
    rw [hpos, hder, push_smul_pos B h10_ne (by positivity)]
  refine ⟨U1_f3, V1_f3, D1_f3, D2_f3, xP, yP, hRegU1, hRegV1,
    fun t => ⟨by simp [U1_f3], by simp [V1_f3]⟩,
    ?_, ?_, hcut1, hrec1, hRegD1, hRegD2, ?_, ?_, ?_, ?_, hcut3, hrec3, ?_⟩
  · simp only [U1_f3, V1_f3, uA, vA, sub_self, zero_smul, one_smul, zero_add]
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.cos_pi]; ext <;> norm_num
  · have h1 := congr_fun hcut1.1 1
    have h2 := congr_fun hcut1.2.1 0
    dsimp [subP, sp, half] at h1 h2
    exact (by simpa [half] using h1 : revLift (cLift B.push (D1_f3 0)) half = _).symm.trans (by simpa [half] using h2)
  · simp only [D1_f3, D2_f3, sub_self, zero_smul, one_smul, zero_add, d11, d21, if_pos le_rfl, xP, yP]
    have hpi : π * (1 / 2 : ℝ) = π / 2 := by ring
    rw [hpi, Real.sin_pi_div_two]; ext <;> norm_num
  · have h1 := congr_fun hcut3.1 1
    have h2 := congr_fun hcut3.2.1 0
    dsimp [subP, sp, half] at h1 h2
    exact (by simpa [half] using h1 : cLift B.push _ _ = _).symm.trans (by simpa [half] using h2)
  · refine ⟨by unfold xP; fun_prop, ?_, fun t => xP_deriv_ne_zero t.1, by simp [xP]; norm_num, by simp [xP]⟩
    intro s hs t ht heq
    have hcos : Real.cos (π * s) = Real.cos (π * t) := by
      have := congr_arg Prod.snd heq; simp [xP] at this; linarith
    have hpi := Real.strictAntiOn_cos.injOn
      ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩ hcos
    nlinarith [Real.pi_pos]
  · refine ⟨by unfold yP; fun_prop, ?_, fun t => yP_deriv_ne_zero t.1, by simp [yP]; norm_num, by simp [yP]⟩
    intro s hs t ht heq
    have hcos : Real.cos (π * s) = Real.cos (π * t) := by
      have := congr_arg Prod.snd heq; simp [yP] at this; linarith
    have hpi := Real.strictAntiOn_cos.injOn
      ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩ hcos
    nlinarith [Real.pi_pos]
  · intro x y _
    obtain ⟨θx, hθxc, hθx0, hθx1, hθxe⟩ := bridge_angle_par_left x
    obtain ⟨θy, hθyc, hθy0, hθy1, hθye⟩ := bridge_angle_neg y
    obtain ⟨Hx, hHx⟩ := homotopyRel_of_angle B
      (by unfold xP; fun_prop : Continuous xP).continuousOn x.smooth.continuous.continuousOn
      (fun t => xP_deriv_ne_zero t.1) x.regular
      (by rw [x.start]; simp [xP]; norm_num) (by rw [x.finish]; simp [xP])
      (by fun_prop : Continuous (fun t : ℝ => -π * t)).continuousOn hθxc
      (by simp [hθx0]) (by simp [hθx1])
      (fun t => xP_angle t.1 t.2) (fun t => hθxe t.1 t.2)
    obtain ⟨Hy, hHy⟩ := homotopyRel_of_angle B
      (by unfold yP; fun_prop : Continuous yP).continuousOn y.smooth.continuous.continuousOn
      (fun t => yP_deriv_ne_zero t.1) y.regular
      (by rw [y.start]; simp [yP]; norm_num) (by rw [y.finish]; simp [yP])
      (by fun_prop : Continuous (fun t : ℝ => π + π * t)).continuousOn hθyc
      (by simp [hθy0]) (by rw [hθy1]; ring)
      (fun t => yP_angle t.1 t.2) (fun t => hθye t.1 t.2)
    -- Assemble baseSq and baseDeg
    let baseSq := [liftH B.push U1_f3, liftH B.push V1_f3] ++
      r1Sq (cLift B.push (U1_f3 1)) (cLift B.push (V1_f3 1))
        (revLift (cLift B.push (D1_f3 0))) (cLift B.push (D2_f3 0)) ++
      [liftH B.push D1_f3, liftH B.push D2_f3] ++
      r1Sq (cLift B.push (D1_f3 1)) (cLift B.push (D2_f3 1))
        (cLift B.push yP) (cLift B.push xP) ++ [Hx, Hy]
    let baseDeg := [B.push (0, 0) (1, 0), B.push (1, 0) (1, 0),
      B.push (0, 1) (1, 0), B.push (1, 1) (1, 0)]
    have hbase : Valid2 baseSq baseDeg
        (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) +
         gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
         gen (cLift B.push x.γ) + gen (cLift B.push y.γ)) := by
      have hUV1 : Valid2 [liftH B.push U1_f3, liftH B.push V1_f3] []
          (gen (oldP B.push (0, 0) 1) + gen (cLift B.push (U1_f3 1)) +
           gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) +
           (gen (oldP B.push (0, 1) 1) + gen (cLift B.push (V1_f3 1)) +
            gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (1, 1) (1, 0)))) := by
        refine ⟨fun H hH => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl; exact hcU1; exact hcV1
        · simp only [bdry2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hbdU1, hbdV1, hU10_old, hV10_old]
      have hD12 : Valid2 [liftH B.push D1_f3, liftH B.push D2_f3] []
          (gen (cLift B.push (D1_f3 0)) + gen (cLift B.push (D1_f3 1)) +
           gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (0, 0) (-1, 0)) +
           (gen (cLift B.push (D2_f3 0)) + gen (cLift B.push (D2_f3 1)) +
            gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)))) := by
        refine ⟨fun H hH => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl; exact hcD1; exact hcD2
        · simp only [bdry2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hbdD1, hbdD2]
      have hHxy : Valid2 [Hx, Hy] baseDeg
          (gen (cLift B.push xP) + gen (cLift B.push x.γ) +
           gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (0, 0) (-1, 0)) +
           (gen (cLift B.push yP) + gen (cLift B.push y.γ) +
            gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0))) +
           (gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) +
            gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (1, 1) (1, 0)))) := by
        refine ⟨fun H hH => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl; exact hHx.1; exact hHy.1
        · simp only [bdry2, baseDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            sqBdry_homRel hHx, sqBdry_homRel hHy, hxP0, hxP1, hyP0, hyP1]
          abel
      have hraw := valid2_append (valid2_append (valid2_append (valid2_append hUV1 hrec1) hD12) hrec3) hHxy
      have hdeq : ((([] ++ []) ++ []) ++ []) ++ baseDeg = baseDeg := by simp
      rw [hdeq] at hraw
      refine ⟨hraw.1, ?_⟩
      rw [hraw.2]
      have e1 : gen (cLift B.push (U1_f3 1)) + gen (cLift B.push (U1_f3 1)) = 0 := chains_add_self _
      have e2 : gen (cLift B.push (V1_f3 1)) + gen (cLift B.push (V1_f3 1)) = 0 := chains_add_self _
      have e3 : gen (cLift B.push (D2_f3 0)) + gen (cLift B.push (D2_f3 0)) = 0 := chains_add_self _
      have e4 : gen (cLift B.push (D1_f3 1)) + gen (cLift B.push (D1_f3 1)) = 0 := chains_add_self _
      have e5 : gen (cLift B.push (D2_f3 1)) + gen (cLift B.push (D2_f3 1)) = 0 := chains_add_self _
      have e6 : gen (cLift B.push xP) + gen (cLift B.push xP) = 0 := chains_add_self _
      have e7 : gen (cLift B.push yP) + gen (cLift B.push yP) = 0 := chains_add_self _
      have e8 : gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (0, 0) (1, 0)) = 0 := chains_add_self _
      have e9 : gen (fun _ : I => B.push (1, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) = 0 := chains_add_self _
      have e10 : gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (0, 1) (1, 0)) = 0 := chains_add_self _
      have e11 : gen (fun _ : I => B.push (1, 1) (1, 0)) + gen (fun _ : I => B.push (1, 1) (1, 0)) = 0 := chains_add_self _
      have e12 : gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 1) (-1, 0)) = 0 := chains_add_self _
      have e13 : gen (fun _ : I => B.push (0, 0) (-1, 0)) + gen (fun _ : I => B.push (0, 0) (-1, 0)) = 0 := chains_add_self _
      have hre :
          (gen (oldP B.push (0, 0) 1) + gen (cLift B.push (U1_f3 1)) +
           gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) +
           (gen (oldP B.push (0, 1) 1) + gen (cLift B.push (V1_f3 1)) +
            gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (1, 1) (1, 0))) +
           (gen (cLift B.push (U1_f3 1)) + gen (cLift B.push (V1_f3 1)) +
            gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D2_f3 0))) +
           (gen (cLift B.push (D1_f3 0)) + gen (cLift B.push (D1_f3 1)) +
            gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (0, 0) (-1, 0)) +
            (gen (cLift B.push (D2_f3 0)) + gen (cLift B.push (D2_f3 1)) +
             gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)))) +
           (gen (cLift B.push (D1_f3 1)) + gen (cLift B.push (D2_f3 1)) +
            gen (cLift B.push yP) + gen (cLift B.push xP)) +
           (gen (cLift B.push xP) + gen (cLift B.push x.γ) +
            gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (0, 0) (-1, 0)) +
            (gen (cLift B.push yP) + gen (cLift B.push y.γ) +
             gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0))) +
            (gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0)) +
             gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (1, 1) (1, 0))))) =
          (gen (cLift B.push (U1_f3 1)) + gen (cLift B.push (U1_f3 1))) +
          (gen (cLift B.push (V1_f3 1)) + gen (cLift B.push (V1_f3 1))) +
          (gen (cLift B.push (D2_f3 0)) + gen (cLift B.push (D2_f3 0))) +
          (gen (cLift B.push (D1_f3 1)) + gen (cLift B.push (D1_f3 1))) +
          (gen (cLift B.push (D2_f3 1)) + gen (cLift B.push (D2_f3 1))) +
          (gen (cLift B.push xP) + gen (cLift B.push xP)) +
          (gen (cLift B.push yP) + gen (cLift B.push yP)) +
          (gen (fun _ : I => B.push (0, 0) (1, 0)) + gen (fun _ : I => B.push (0, 0) (1, 0))) +
          (gen (fun _ : I => B.push (1, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0))) +
          (gen (fun _ : I => B.push (1, 0) (1, 0)) + gen (fun _ : I => B.push (1, 0) (1, 0))) +
          (gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (0, 1) (1, 0))) +
          (gen (fun _ : I => B.push (0, 1) (1, 0)) + gen (fun _ : I => B.push (0, 1) (1, 0))) +
          (gen (fun _ : I => B.push (1, 1) (1, 0)) + gen (fun _ : I => B.push (1, 1) (1, 0))) +
          (gen (fun _ : I => B.push (1, 1) (-1, 0)) + gen (fun _ : I => B.push (1, 1) (-1, 0))) +
          (gen (fun _ : I => B.push (0, 0) (-1, 0)) + gen (fun _ : I => B.push (0, 0) (-1, 0))) +
          (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) +
           gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
           gen (cLift B.push x.γ) + gen (cLift B.push y.γ)) := by abel
      rw [hre, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]; simp
    refine ⟨Hx, Hy, hHx, hHy, ?_, ?_⟩
    · -- Local Case 1 (d = ±1)
      intro d hd
      obtain ⟨hf0Sq, hf0Deg, h0inf, h0bd⟩ := fig3_halfFiber_chain B (0, 0) hd
      obtain ⟨hf1Sq, hf1Deg, h1inf, h1bd⟩ := fig3_halfFiber_chain B (1, 1) hd
      have ⟨hht_c, hht_bd⟩ := fig3_htSq_valid B hd
      have hmid : Valid2 [htSq B.push d (D1_f3 0), revSq (revP (cLift B.push (D1_f3 0)))] []
          (gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
           gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
           gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0)))) := by
        refine ⟨fun H hH => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl
          · exact hht_c
          · exact continuous_revSq (continuous_revP hc_D10)
        · simp only [bdry2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hht_bd, sqBdry_revSq, revP_revP]
          have hself : gen (revP (cLift B.push (D1_f3 0))) + gen (revP (cLift B.push (D1_f3 0))) = 0 :=
            chains_add_self _
          calc (gen (revLift (cLift B.push (D1_f3 0))) + gen (revP (cLift B.push (D1_f3 0))) +
                gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
                gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0)))) +
               (gen (revP (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)))
              = (gen (revP (cLift B.push (D1_f3 0))) + gen (revP (cLift B.push (D1_f3 0)))) +
                (gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
                 gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
                 gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0)))) := by abel
            _ = _ := by rw [hself, zero_add]
      have h0val : Valid2 hf0Sq hf0Deg
          (gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) + hfCh B.push (0, 0) d) :=
        ⟨fun H hH => (h0inf.1 H hH).1, h0bd⟩
      have h1val : Valid2 hf1Sq hf1Deg
          (gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0))) + hfCh B.push (1, 1) d) :=
        ⟨fun H hH => (h1inf.1 H hH).1, h1bd⟩
      have hcomb := valid2_append (valid2_append (valid2_append hbase hmid) h0val) h1val
      have hdeq : baseDeg ++ [] ++ hf0Deg ++ hf1Deg = baseDeg ++ hf0Deg ++ hf1Deg := by simp
      rw [hdeq] at hcomb
      refine ⟨hf0Sq, hf1Sq, hf0Deg, hf1Deg, h0inf, h1inf, hcomb.1, ?_⟩
      rw [hcomb.2]
      have c1 : gen (revLift (cLift B.push (D1_f3 0))) + gen (revLift (cLift B.push (D1_f3 0))) = 0 :=
        chains_add_self _
      have c2 : gen (cLift B.push (D1_f3 0)) + gen (cLift B.push (D1_f3 0)) = 0 := chains_add_self _
      have c3 : gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
          gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) = 0 := chains_add_self _
      have c4 : gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0))) +
          gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0))) = 0 := chains_add_self _
      have hre :
          (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) +
           gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
           gen (cLift B.push x.γ) + gen (cLift B.push y.γ) +
           (gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
            gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
            gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0)))) +
           (gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) + hfCh B.push (0, 0) d) +
           (gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0))) + hfCh B.push (1, 1) d)) =
          (gen (revLift (cLift B.push (D1_f3 0))) + gen (revLift (cLift B.push (D1_f3 0)))) +
          (gen (cLift B.push (D1_f3 0)) + gen (cLift B.push (D1_f3 0))) +
          (gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0))) +
           gen (fun s : I => B.push (0, 0) (rot2D (d * π * s.1) (1, 0)))) +
          (gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0))) +
           gen (fun s : I => B.push (1, 1) (rot2D (d * π * s.1) (1, 0)))) +
          (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) +
           hfCh B.push (0, 0) d + hfCh B.push (1, 1) d +
           gen (cLift B.push x.γ) + gen (cLift B.push y.γ)) := by abel
      rw [hre, c1, c2, c3, c4]; simp
    · -- Global Case 1A (1-to-1, no + z)
      intro R e₁ e₂ he₂ _ _ he20 he21
      have hd1_0 : revLift (cLift B.push (D1_f3 0)) 0 = e₂ 1 := by
        rw [he21]; dsimp [revLift, revP, cLift]
        have hpos : D1_f3 0 1 = (0, 0) := by simp [D1_f3, d10, uA]
        have hder : deriv (D1_f3 0) 1 = (-1, 0) := by rw [(hasDerivAt_D1_f3 0 1).deriv]; simp [dd10]
        rw [sub_zero, hpos, hder, ← push_neg B hN10_ne]
        congr 1; ext <;> norm_num
      have hd1_1 : revLift (cLift B.push (D1_f3 0)) 1 = e₂ 0 := by
        rw [he20]; dsimp [revLift, revP, cLift]
        have hpos : D1_f3 0 0 = (1, 1) := by simp [D1_f3, d10, vA]; norm_num
        have hder : deriv (D1_f3 0) 0 = (-1, 0) := by rw [(hasDerivAt_D1_f3 0 0).deriv]; simp [dd10]
        rw [sub_self, hpos, hder, ← push_neg B hN10_ne]
        congr 1; ext <;> norm_num
      have hrev := valid2_rev2Sq R hc_d1 he₂ hd1_0 hd1_1
      rw [revLift_revLift] at hrev
      have hcomb := valid2_append hbase hrev
      rw [List.append_nil] at hcomb
      refine ⟨hcomb.1, ?_⟩
      rw [hcomb.2]
      have c1 : gen (revLift (cLift B.push (D1_f3 0))) + gen (revLift (cLift B.push (D1_f3 0))) = 0 :=
        chains_add_self _
      have c2 : gen (cLift B.push (D1_f3 0)) + gen (cLift B.push (D1_f3 0)) = 0 := chains_add_self _
      have c3 : gen e₁ + gen e₁ = 0 := chains_add_self _
      calc (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) +
            gen (revLift (cLift B.push (D1_f3 0))) + gen (cLift B.push (D1_f3 0)) +
            gen (cLift B.push x.γ) + gen (cLift B.push y.γ)) +
           (gen (revLift (cLift B.push (D1_f3 0))) + gen e₂ + gen (cLift B.push (D1_f3 0)) + gen (revLift e₂))
          = (gen (revLift (cLift B.push (D1_f3 0))) + gen (revLift (cLift B.push (D1_f3 0)))) +
            (gen (cLift B.push (D1_f3 0)) + gen (cLift B.push (D1_f3 0))) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) + gen e₂ +
             gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + gen (revLift e₂)) := by abel
        _ = (gen e₁ + gen e₁) +
            (gen (oldP B.push (0, 0) 1) + gen (oldP B.push (0, 1) 1) + gen e₂ +
             gen (cLift B.push x.γ) + gen (cLift B.push y.γ) + gen (revLift e₂)) := by
              rw [c1, c2, c3]; simp
        _ = (gen (oldP B.push (0, 0) 1) + gen e₁ + gen (oldP B.push (0, 1) 1) + gen e₂) +
            (gen (cLift B.push x.γ) + gen e₁ + gen (cLift B.push y.γ) + gen (revLift e₂)) := by abel

end SolutionParts

end OMA.P_mo_445087_c3

theorem OMA.solution : type_of% @OMA.S_mo_445087_c3.main :=
  fun _ _ _ _ _ _ _ _ B =>
    ⟨OMA.P_mo_445087_c3.sol_case2 B, OMA.P_mo_445087_c3.sol_case1 B⟩
