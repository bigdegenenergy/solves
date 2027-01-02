import OMAStatements.S_mo_233553_c2

open OMA.S_mo_233553_c2

theorem OMA.solution : type_of% @OMA.S_mo_233553_c2.main := by
  classical
  intro T n k d hk hkn hd hdn hb
  have mono {a b c e : ℕ} (h : a ≤ b) :
      feasible T c e b → feasible T c e a := by
    rintro ⟨C, hC, hr, hw⟩
    exact ⟨C, hC, hr, fun x hx hn => h.trans (hw x hx hn)⟩
  have bound {m j e : ℕ} (hj : 0 < j) (hf : feasible T m j e) : e ≤ m := by
    obtain ⟨C, _, hr, hw⟩ := hf
    have hn : Module.finrank (ZMod 2) C ≠ 0 := by omega
    letI : Nontrivial C := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
    obtain ⟨x, hx⟩ := exists_ne (0 : C)
    have hval : (x : Fin m → ZMod 2) ≠ 0 := by
      intro hz
      exact hx (Subtype.ext hz)
    exact (hw x x.property hval).trans (by simpa using Finset.card_filter_le Finset.univ (fun i => (x : Fin m → ZMod 2) i ≠ 0))
  have iff_le {m j e : ℕ} (hj : 0 < j) (he : 0 < e) :
      feasible T m j e ↔ e ≤ BKLC T m j := by
    unfold BKLC
    constructor
    · intro hf
      exact Nat.le_findGreatest (bound hj hf) hf
    · intro h
      exact mono h (Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt (he.trans_le h)))
  have hf : feasible T n k d := (iff_le hk hd).mpr (by omega)
  have shorter {m : ℕ} : BKLC T m k < d ↔ ¬ feasible T m k d := by
    rw [iff_le hk hd, not_le]
  have larger {j : ℕ} (hj : 0 < j) : BKLC T n j < d ↔ ¬ feasible T n j d := by
    rw [iff_le hj hd, not_le]
  have hl : BLLC T k d n ↔ ∀ m < n, BKLC T m k < d := by
    constructor
    · intro h m hm
      exact shorter.mpr (fun hfm => (Nat.not_le_of_gt hm) (h.2 m hfm))
    · intro h
      refine ⟨hf, fun m hfm => ?_⟩
      exact Nat.le_of_not_gt (fun hm => shorter.mp (h m hm) hfm)
  have hj : BDLC T n d k ↔ ∀ j > k, BKLC T n j < d := by
    constructor
    · intro h j hj
      exact (larger (hk.trans hj)).mpr (fun hfj => (Nat.not_le_of_gt hj) (h.2 j hfj))
    · intro h
      refine ⟨hf, fun j hfj => ?_⟩
      exact Nat.le_of_not_gt (fun hj => (larger (hk.trans hj)).mp (h j hj) hfj)
  refine ⟨?_, hl, hj, ?_⟩
  · intro h
    have hle := (iff_le hk (e := d+1) (by omega)).mp h.1
    omega
  · intro hc
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨hl.mp h₁ _ (by omega), hj.mp h₂ _ (by omega)⟩
    · rintro ⟨h₁, h₂⟩
      constructor
      · apply hl.mpr
        intro m hm
        exact shorter.mpr (fun hfm => shorter.mp h₁
          (hc m k d (n-1) k (by omega) hk le_rfl hfm))
      · apply hj.mpr
        intro j hj
        exact (larger (hk.trans hj)).mpr (fun hfj => (larger (by omega)).mp h₂
          (hc n j d n (k+1) le_rfl (by omega) (by omega) hfj))
