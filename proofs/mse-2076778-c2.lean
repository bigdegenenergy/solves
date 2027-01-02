import OMAStatements.S_mse_2076778_c2

open OMA.S_mse_2076778_c2

private def shift (w h s : ℤ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1 * w + q.2 * s, q.2 * h)

private def residue (w h s : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((z.1 - z.2 / h * s) % w, z.2 % h)

private def quotient (w h s : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((z.1 - z.2 / h * s) / w, z.2 / h)

private theorem same_residue {w h s : ℤ} (hw : 0 < w) (hh : 0 < h)
    (q z : ℤ × ℤ) : residue w h s (shift w h s q + z) = residue w h s z := by
  rcases q with ⟨a,b⟩
  rcases z with ⟨x,y⟩
  have hd : (b * h + y) / h = b + y / h := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hh)]
    omega
  apply Prod.ext
  · change (a * w + b * s + x - (b * h + y) / h * s) % w = _
    rw [hd]
    have he : a * w + b * s + x - (b + y / h) * s =
        x - y / h * s + a * w := by ring
    rw [he, Int.add_mul_emod_self_right]
    rfl
  · change (b * h + y) % h = y % h
    rw [Int.add_comm, Int.add_mul_emod_self_right]

private theorem split_z (w h s : ℤ) (z : ℤ × ℤ) :
    shift w h s (quotient w h s z) + residue w h s z = z := by
  apply Prod.ext
  · change (z.1 - z.2 / h * s) / w * w + z.2 / h * s +
      (z.1 - z.2 / h * s) % w = z.1
    have he := Int.emod_add_ediv_mul (z.1 - z.2 / h * s) w
    omega
  · change z.2 / h * h + z.2 % h = z.2
    have he := Int.emod_add_ediv_mul z.2 h
    omega

private instance {n} (p : Fin n → ℤ × ℤ) (i j : Fin n) :
    Decidable (touch p i j) := by
  unfold touch
  infer_instance

private theorem cert {n w h : ℕ} (hw : 0 < w) (hh : 0 < h) (s : ℤ)
    (p : Fin n → ℤ × ℤ) (c : ℤ × ℤ) (root : Fin n) (rank : Fin n → ℕ)
    (hc : ∀ i, i = root ∨ ∃ j, rank j < rank i ∧
      decide (touch p i j) = true)
    (hr : (Finset.univ.image fun z : Bool × Cell n =>
      residue w h s (oriented p c z)).card = Fintype.card (Bool × Cell n))
    (hs : Fintype.card (Bool × Cell n) = w * h) : tiles n := by
  have reach (i : Fin n) : Relation.ReflTransGen (touch p) i root := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      rcases hc i with rfl | ⟨j, hj, ht⟩
      · exact .refl
      · exact Relation.ReflTransGen.head (of_decide_eq_true ht) (ih j hj)
  let f := fun z : Bool × Cell n => residue w h s (oriented p c z)
  have hinj : Function.Injective f := by
    intro a b hab
    exact (Finset.card_image_iff.mp hr) (Finset.mem_univ a) (Finset.mem_univ b) hab
  let box := (Finset.Ico (0 : ℤ) w) ×ˢ (Finset.Ico (0 : ℤ) h)
  have hbox (z : ℤ × ℤ) : residue w h s z ∈ box := by
    simp only [box, Finset.mem_product, Finset.mem_Ico, residue]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩
  have hfull : Finset.univ.image f = box := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact hbox _
    · rw [show (Finset.univ.image f).card = _ from hr, hs]
      simp [box, Int.card_Ico]
  have hshift : Function.Injective (shift w h s) := by
    intro a b hab
    have ey := congrArg Prod.snd hab
    change a.2 * (h : ℤ) = b.2 * h at ey
    have ey' : a.2 = b.2 := (mul_right_cancel₀ (by omega : (h : ℤ) ≠ 0)) ey
    have ex := congrArg Prod.fst hab
    change a.1 * (w : ℤ) + a.2 * s = b.1 * w + b.2 * s at ex
    rw [ey', add_right_cancel_iff] at ex
    exact Prod.ext ((mul_right_cancel₀ (by omega : (w : ℤ) ≠ 0)) ex) ey'
  refine ⟨p, root, c, shift w h s, reach, ?_, ?_⟩
  · rintro ⟨a,u⟩ ⟨b,v⟩ hab
    change shift w h s a + oriented p c u = shift w h s b + oriented p c v at hab
    have he := congrArg (residue w h s) hab
    rw [same_residue (by omega) (by omega), same_residue (by omega) (by omega)] at he
    have huv := hinj he
    subst v
    exact Prod.ext (hshift (add_right_cancel hab)) rfl
  · intro z
    have hz := hbox z
    rw [← hfull] at hz
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hz
    let a := quotient w h s z
    let b := quotient w h s (oriented p c u)
    refine ⟨(a - b, u), ?_⟩
    change shift w h s (a - b) + oriented p c u = z
    have hd : shift w h s (a - b) = shift w h s a - shift w h s b := by
      apply Prod.ext <;> simp [shift] <;> ring
    have hz' : shift w h s a + residue w h s z = z := split_z w h s z
    have hu' : shift w h s b + residue w h s z = oriented p c u := by
      change residue w h s (oriented p c u) = residue w h s z at hu
      rw [← hu]
      exact split_z w h s _
    calc
      _ = shift w h s a + residue w h s z := by rw [hd, ← hu']; abel
      _ = z := hz'

private def pieces (n : ℕ) : List (Bool × Cell n) :=
  [false, true].flatMap fun b =>
    (List.finRange n).flatMap fun k =>
      (List.finRange (k.val + 1)).flatMap fun i =>
        (List.finRange (k.val + 1)).map fun j => (b, ⟨k, i, j⟩)

private def mask (zs : List (ℤ × ℤ)) : ℕ :=
  zs.foldr (fun z m => 2 ^ z.1.toNat ||| m) 0

private theorem mask_mem (i : ℕ) (zs : List (ℤ × ℤ))
    (h : (mask zs).testBit i = true) : ∃ z ∈ zs, z.1.toNat = i := by
  induction zs with
  | nil => simp [mask] at h
  | cons z zs ih =>
    change (2 ^ z.1.toNat ||| mask zs).testBit i = true at h
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨z, List.mem_cons_self, h⟩
    · obtain ⟨v, hv, he⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, he⟩

private theorem card_check {n w : ℕ} (s : ℤ) (p : Fin n → ℤ × ℤ) (c : ℤ × ℤ)
    (hw : 0 < w) (hs : mask ((pieces n).map fun z =>
      residue w 1 s (oriented p c z)) = 2 ^ w - 1) (hsz : Fintype.card (Bool × Cell n) = w) :
    (Finset.univ.image fun z : Bool × Cell n =>
      residue w 1 s (oriented p c z)).card = Fintype.card (Bool × Cell n) := by
  let f := fun z : Bool × Cell n => residue w 1 s (oriented p c z)
  let target := (Finset.Ico (0 : ℤ) w).image fun x => (x, (0 : ℤ))
  have htarget : target.card = w := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp [Int.card_Ico]
  change (Finset.univ.image f).card = _
  apply le_antisymm Finset.card_image_le
  change Fintype.card (Bool × Cell n) ≤ _
  refine (hsz.trans htarget.symm).le.trans ?_
  apply Finset.card_le_card
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx₀, hxw⟩ := Finset.mem_Ico.mp hx
  have ht : (mask ((pieces n).map f)).testBit x.toNat = true := by
    rw [show mask ((pieces n).map f) = _ from hs, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨v, hv, he⟩ := mask_mem _ _ ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
  refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Prod.ext ?_ ?_⟩
  · have hp : 0 ≤ (f u).1 := Int.emod_nonneg _ (by omega)
    omega
  · change (oriented p c u).2 % 1 = 0
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mse_2076778_c2.main := by
  constructor
  · exact cert (w := 770) (h := 1) (by decide) (by decide) 522
      ![(285,-3), (275,10), (282,-3), (282,-7), (286,-7),
        (285,-2), (275,-7), (277,10), (273,-16), (275,0)]
      (1,0) (9 : Fin 10) ![2,1,1,2,2,1,1,1,2,0]
      (by decide) (card_check _ _ _ (by decide) (by rfl) (by decide)) (by decide)
  · refine ⟨11, by decide, ?_⟩
    exact cert (w := 1012) (h := 1) (by decide) (by decide) 952
      ![(453,7), (476,-1), (473,0), (447,-4), (473,3), (462,11),
        (447,0), (454,0), (461,-9), (451,-10), (462,0)]
      (1,0) (10 : Fin 11) ![2,2,1,3,1,1,2,1,1,2,0]
      (by decide) (card_check _ _ _ (by decide) (by rfl) (by decide)) (by decide)
