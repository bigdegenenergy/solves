import OMAStatements.S_oeis_a396884_c2
import Mathlib.Tactic

open OMA.S_oeis_a396884_c2

private theorem moveInjective {f : Cell → Cell} (h : Move f) :
    Function.Injective f := by
  induction h with
  | shift a b c h =>
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    change (x+a,y+b,z+c) = (u+a,v+b,w+c) at he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  | swapY =>
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    change (y,x,z) = (v,u,w) at he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  | swapZ =>
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    change (z,y,x) = (w,v,u) at he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  | comp _ _ hf hg =>
    intro p q he
    exact hg (hf he)

theorem OMA.solution : type_of% @OMA.S_oeis_a396884_c2.main := by
  have hd : dimer base tip := by simp [dimer, base, tip]
  have hne : base ≠ tip := by simp [base, tip]
  refine ⟨hd, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c⟩ q ⟨hs, hq⟩
    change a+b+c = 0 at hs
    have hn : -a + -b + -c = 0 := by omega
    have hm := Move.shift (-a) (-b) (-c) hn
    rcases hq with hq | hq | hq <;> subst q
    · refine ⟨_, hm, ?_, ?_⟩ <;>
        simp [base, tip, add_neg_cancel, show a+1 + -a = 1 by omega]
    · refine ⟨_, Move.comp Move.swapY hm, ?_, ?_⟩ <;>
        simp [base, tip, add_neg_cancel, show b+1 + -b = 1 by omega]
    · refine ⟨_, Move.comp Move.swapZ hm, ?_, ?_⟩ <;>
        simp [base, tip, add_neg_cancel, show c+1 + -c = 1 by omega]
  · intro R C hi hc
    obtain ⟨f,hf,hb,ht⟩ := hc base tip hd
    have hn : f base ≠ f tip := fun he => hne (hi f hf _ _ he)
    cases C with
    | nil => simp at hb
    | cons x xs =>
      cases xs with
      | nil =>
        simp at hb ht
        exact (hn (hb.trans ht.symm)).elim
      | cons y ys => simp
  · intro C hc hl
    obtain ⟨f,hf,hb,ht⟩ := hc base tip hd
    have hn : f base ≠ f tip := fun he => hne (moveInjective hf he)
    refine ⟨f,hf,?_⟩
    match C with
    | [x,y] =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ht
      intro p
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hb with hb | hb <;> rcases ht with ht | ht
      · exact (hn (hb.trans ht.symm)).elim
      · rw [hb, ht]
      · rw [hb, ht, or_comm]
      · exact (hn (hb.trans ht.symm)).elim
    | [] => simp at hl
    | [_] => simp at hl
    | _ :: _ :: _ :: _ => simp at hl
