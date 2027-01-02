import OMAStatements.S_arxiv_2503_13692_c2

open OMA.S_arxiv_2503_13692_c2
open scoped BigOperators

namespace OMA.P_arxiv_2503_13692_c2

abbrev Test (n : ℕ) := (Fin n → Bool) → (Fin n → Bool) → Bool
abbrev Tag (n : ℕ) := (Fin n → ℕ) → Option ℕ
abbrev Code (n : ℕ) := Test n × Tag n

def count {q n : ℕ} (a : Fin q → Fin n) (x : Fin n → Bool) : ℕ :=
  ∑ i, if x (a i) then 1 else 0

noncomputable def tag {q n : ℕ} (a : Fin q → Fin n) (j : Fin q) : Tag n :=
  fun x => open Classical in if Function.Injective (x ∘ a) then some (x (a j)) else none

noncomputable def code {q n : ℕ} (hq : q.Prime) (a : Fin q → Fin n) : Code n :=
  (fun x y => decide (count a x ≤ count a y), tag a ⟨0, hq.pos⟩)

def pull {m n : ℕ} (b : Fin m → Fin n) (c : Code m) : Code n :=
  (fun x y => c.1 (x ∘ b) (y ∘ b), fun x => c.2 (x ∘ b))

theorem pull_code {q m n : ℕ} (hq : q.Prime) (a : Fin q → Fin m) (b : Fin m → Fin n) :
    pull b (code hq a) = code hq (b ∘ a) := rfl

noncomputable def M : Minion where
  elt n := {c : Code (n + 1) // ∃ q, ∃ hq : q.Prime, ∃ a : Fin q → Fin (n + 1), c = code hq a}
  minor b f := ⟨pull b f.1, by
    obtain ⟨q, hq, a, ha⟩ := f.2
    exact ⟨q, hq, b ∘ a, by rw [ha, pull_code]⟩⟩
  minor_id f := Subtype.ext (Prod.eta _)
  minor_comp _ _ _ := rfl

noncomputable def decode (n : ℕ) :
    Option (Σ q : Fin (n + 1), (Fin q.val → Fin n) × Fin q.val) → Tag n
  | none => fun _ => none
  | some ⟨_, a, j⟩ => tag a j

theorem finiteM : IsLocallyFinite M := by
  intro n
  have ht (f : M.elt n) : f.val.2 ∈ Set.range (decode (n + 1)) := by
    obtain ⟨q, hq, a, ha⟩ := f.property
    by_cases h : q ≤ n + 1
    · exact ⟨some ⟨⟨q, by omega⟩, a, ⟨0, hq.pos⟩⟩, by rw [ha]; rfl⟩
    · refine ⟨none, ?_⟩
      rw [ha]
      funext x
      have hn : ¬ Function.Injective (x ∘ a) := by
        intro hi
        have hc := Fintype.card_le_of_injective a (fun _ _ e => hi (congrArg x e))
        simpa using (not_le_of_gt (Nat.lt_of_not_ge h)) (by simpa using hc)
      simp [decode, code, tag, hn]
  exact Finite.of_injective (fun f : M.elt n => (f.val.1, (⟨f.val.2, ht f⟩ : Set.range (decode (n + 1)))))
    (fun _ _ e => Subtype.ext (congrArg (fun z : Test (n + 1) × Set.range (decode (n + 1)) => (z.1, z.2.val)) e))

theorem symmetric_impossible {n : ℕ} (hp : (n + 1).Prime) (f : M.elt n)
    (hf : ∀ e : Equiv.Perm (Fin (n + 1)), M.minor e f = f) : False := by
  classical
  obtain ⟨q, hq, a, ha⟩ := f.property
  have he (e : Equiv.Perm (Fin (n + 1))) : code hq (e ∘ a) = code hq a := by
    have h := congrArg Subtype.val (hf e)
    change pull e f.val = f.val at h
    rwa [ha, pull_code] at h
  let w (i : Fin (n + 1)) := count a (fun j => decide (j = i))
  have hw (i j : Fin (n + 1)) : w i = w j := by
    have h := congrArg (fun c : Code (n + 1) =>
      c.1 (fun k => decide (k = i)) (fun k => decide (k = j))) (he (Equiv.swap i j))
    have h' : decide (w j ≤ w i) = decide (w i ≤ w j) := by
      simpa [code, count, w, Function.comp_apply, Equiv.swap_apply_eq_iff] using h
    have hh : (w j ≤ w i) ↔ (w i ≤ w j) := decide_eq_decide.mp h'
    omega
  have hs : ∑ i, w i = q := by
    simp only [w, count, Bool.decide_coe]
    rw [Finset.sum_comm]
    simp
  have hqeq : q = n + 1 := by
    apply ((Nat.prime_dvd_prime_iff_eq hp hq).mp _).symm
    refine ⟨w 0, ?_⟩
    simpa [fun i => hw i 0] using hs.symm
  have hpos : 0 < w 0 := by
    by_contra! h
    exact hq.ne_zero (by simpa [fun i => hw i 0, Nat.eq_zero_of_le_zero h] using hs.symm)
  have hsurj : Function.Surjective a := by
    intro i
    by_contra! h
    have hz : w i = 0 := by simp [w, count, h]
    exact (Nat.ne_of_gt (hw i 0 ▸ hpos)) (hw i 0 ▸ hz)
  have hi : Function.Injective a :=
    hsurj.injective_of_finite (finCongr hqeq)
  have hn : 1 < n + 1 := hp.one_lt
  let j : Fin (n + 1) := ⟨if (a ⟨0, hq.pos⟩).val = 0 then 1 else 0, by split <;> omega⟩
  have hj : a ⟨0, hq.pos⟩ ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    change _ = if _ = 0 then 1 else 0 at hv
    split at hv <;> omega
  let e := Equiv.swap (a ⟨0, hq.pos⟩) j
  have ht := congrArg (fun c : Code (n + 1) => c.2 Fin.val) (he e)
  have heinj : Function.Injective (Fin.val ∘ (e ∘ a)) :=
    Fin.val_injective.comp (e.injective.comp hi)
  have hainj : Function.Injective (Fin.val ∘ a) := Fin.val_injective.comp hi
  have hval : j.val = (a ⟨0, hq.pos⟩).val := by
    simpa [code, tag, heinj, hainj, e] using ht
  exact hj (Fin.ext hval.symm)

end OMA.P_arxiv_2503_13692_c2

open OMA.P_arxiv_2503_13692_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_13692_c2.main) := by
  classical
  intro h
  obtain ⟨N, ⟨d, k, u, hu, hui⟩, ⟨v, hv⟩, w, hw⟩ := h M finiteM
  obtain ⟨p, hpbig, hp⟩ := Nat.exists_infinite_primes (d + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let f : M.elt n := ⟨code hp id, _, hp, id, rfl⟩
  apply symmetric_impossible hp (w n (v n f))
  intro e
  have hm (l : ℕ) (hl : l + 1 < n + 1) (x : Fin (n + 1) → Fin (l + 1)) : M.minor x (M.minor e f) = M.minor x f := by
    have hsmall (a : Fin (n + 1) → Fin (l + 1)) : ¬ Function.Injective a := by
      intro ha
      have hc := Fintype.card_le_of_injective a ha
      simp only [Fintype.card_fin] at hc
      omega
    apply Subtype.ext
    change code hp (x ∘ e) = code hp x
    apply Prod.ext
    · funext y z
      have hc (t : Fin (l + 1) → Bool) : count (x ∘ e) t = count x t := by
        exact Equiv.sum_comp e (fun i => if t (x i) then (1 : ℕ) else 0)
      simp [code, hc]
    · funext t
      have hn (a : Fin (n + 1) → Fin (l + 1)) : ¬ Function.Injective (t ∘ a) :=
        fun hi => hsmall a (fun _ _ eq => hi (congrArg t eq))
      simp [code, tag, hn]
  have hvf : N.minor e (v n f) = v n f := by
    apply hui n
    rw [← hv n n e f]
    funext x
    cases d with
    | zero => exact Fin.elim0 (x 0)
    | succ l =>
      have h₁ := (hu n l x (v n (M.minor e f))).symm.trans
        (congrArg (u l) (hv n l x (M.minor e f)).symm)
      have h₂ := (hu n l x (v n f)).symm.trans (congrArg (u l) (hv n l x f).symm)
      exact (congrFun h₁ id).trans ((congrArg (fun a => u l (v l a) id) (hm l (by omega) x)).trans
        (congrFun h₂ id).symm)
  rw [← hw, hvf]
