import OMAStatements.S_mo_292152_c2

open OMA.S_mo_292152_c2


private theorem family (n : ℕ) :
    ∃ d a : ℕ, 0 < d ∧ d < a ∧ n < a ∧ d % 3 = 1 ∧ a % 3 = 1 ∧
      (bez d a).cost = 5*n+6 ∧
      (d : ℤ)*(bez d a).val.1 + (a : ℤ)*(bez d a).val.2 = 1 := by
  induction n with
  | zero =>
      have hz : bez 0 1 = ⟨(0,1),1⟩ := by rw [bez.eq_def]; rfl
      have ho : bez 1 4 = ⟨(1,0),6⟩ := by
        rw [bez.eq_def 1 4, dif_neg (by omega : (1 : ℕ) ≠ 0)]
        rw [show (4 : ℕ)%1 = 0 by decide, hz]
        rfl
      refine ⟨1, 4, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩ <;>
        rw [ho] <;> decide
  | succ n ih =>
      obtain ⟨d,a,hd,hlt,hn,hd3,ha3,hcost,hval⟩ := ih
      have hr : (3*a+d)%a = d := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      have hq : (3*a+d)/a = 3 := by
        apply Nat.div_eq_of_lt_le <;> omega
      have hbez := bez.eq_def a (3*a+d)
      rw [dif_neg (by omega : a ≠ 0), hr, hq] at hbez
      refine ⟨a,3*a+d,by omega,by omega,by omega,ha3,by omega,?_,?_⟩
      · rw [hbez]
        change (bez d a).cost + 5 = _
        omega
      · rw [hbez]
        push_cast
        linear_combination hval

set_option maxHeartbeats 1500000 in
private theorem gap (a b c m : ℕ) (ha : a = 3*m+1)
    (hc : c = 3*b-a) (hab : a < b) (hm : 1 ≤ m) (hcop : a.Coprime b) :
    ThreeGap a b c (c*m-a) := by
  have hbc : a+c = 3*b := by omega
  have hcb : 2*b < c := by omega
  have htop : a ≤ c*m := by nlinarith
  have weight (i : ℕ) (hi : i < a) : b*(i%3)+c*(i/3) ≤ c*m := by
    by_cases h : i/3 = m
    · have : i%3 = 0 := by omega
      simp [h,this]
    · have : i/3+1 ≤ m := by omega
      have h₁ := Nat.mul_le_mul_left c this
      have h₂ := Nat.mul_le_mul_left b (show i%3 ≤ 2 by omega)
      nlinarith
  have weightmod (i : ℕ) :
      (b*(i%3)+c*(i/3)) % a = (b*i)%a := by
    have e : b*(i%3)+c*(i/3)+a*(i/3) = b*i := by
      have e₁ := congrArg (b*·) (Nat.mod_add_div i 3)
      have e₂ := congrArg (· * (i/3)) hbc
      nlinarith only [e₁,e₂]
    rw [← e, Nat.add_mod (b*(i%3)+c*(i/3)), Nat.mul_mod_right, add_zero, Nat.mod_mod]
  constructor
  · rintro ⟨x,y,z,he⟩
    let j := y+3*z
    have ej : b*j = b*y+c*z+a*z := by dsimp [j]; nlinarith
    have ht := Nat.sub_add_cancel htop
    have ef : b*(3*m) = (c*m-a)+a*(m+1) := by
      have e := congrArg (· * m) hbc
      nlinarith
    have hh : b*j % a = b*(3*m) % a := by
      rw [ej,ef]
      have ee : b*y+c*z+a*z+a*x = (c*m-a)+a*z := by nlinarith
      have modadd (v k : ℕ) : (v+a*k)%a = v%a := by
        rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      simpa only [modadd] using congrArg (· % a) ee
    have hjmod : j % a = (3*m)%a := by
      exact Nat.ModEq.cancel_left_of_coprime hcop hh
    rw [Nat.mod_eq_of_lt (by omega : 3*m<a)] at hjmod
    have hj : j = 3*m+a*(j/a) := by
      have := Nat.mod_add_div j a
      omega
    have hz : z ≤ m+(m+1)*(j/a) := by
      have hjz : 3*z ≤ j := by dsimp [j]; omega
      have hmul := Nat.mul_le_mul_right (j/a) (show a ≤ 3*(m+1) by omega)
      nlinarith
    have hmul := Nat.mul_le_mul_left a hz
    have hbmul := Nat.mul_le_mul_right (j/a) (show a*(m+1) ≤ b*a by
      rw [mul_comm b a]
      exact Nat.mul_le_mul_left a (by omega))
    have ebj : b*j = b*(3*m)+b*a*(j/a) := calc
      b*j = b*(3*m+a*(j/a)) := congrArg (b*·) hj
      _ = _ := by ring
    nlinarith
  · intro v hv
    by_contra! hlarge
    obtain ⟨i,hi,ei⟩ := Nat.exists_mul_mod_eq_of_coprime v hcop.symm (by omega)
    have ew := weightmod i
    rw [ei] at ew
    have hw := weight i hi
    have hwa : b*(i%3)+c*(i/3) < v+a := by omega
    have hdiv : (b*(i%3)+c*(i/3))/a ≤ v/a := by
      by_contra! hh
      have hmul := Nat.mul_le_mul_left a hh
      have := Nat.mod_add_div v a
      have := Nat.mod_add_div (b*(i%3)+c*(i/3)) a
      rw [Nat.mul_succ] at hmul
      omega
    apply hv
    refine ⟨v/a-(b*(i%3)+c*(i/3))/a,i%3,i/3,?_⟩
    have := Nat.mod_add_div v a
    have := Nat.mod_add_div (b*(i%3)+c*(i/3)) a
    rw [Nat.mul_sub_left_distrib]
    have hmul := Nat.mul_le_mul_left a hdiv
    omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_292152_c2.main := by
  intro n
  obtain ⟨d,a,hd,hda,ha,hd3,ha3,hcost,hval⟩ := family (2*n+4)
  let b := a+d
  let c := 2*a+3*d
  let m := a/3
  let f := c*m-a
  have ham : a = 3*m+1 := by dsimp [m]; omega
  have hm : 1 ≤ m := by omega
  have hb : a < b := by dsimp [b]; omega
  have hc : a+c = 3*b := by dsimp [b,c]; omega
  have hcb : 2*b < c := by omega
  have hdab : b-a = d := by dsimp [b]; omega
  have hdcp : a.Coprime d := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hx : ((a.gcd d : ℕ) : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.gcd_dvd_right a d
    have hy : ((a.gcd d : ℕ) : ℤ) ∣ (a : ℤ) := by exact_mod_cast Nat.gcd_dvd_left a d
    have hh := dvd_add (dvd_mul_of_dvd_left hx (bez d a).val.1)
      (dvd_mul_of_dvd_left hy (bez d a).val.2)
    rw [hval] at hh
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity : 0 ≤ ((a.gcd d : ℕ) : ℤ)) hh
  have habcp : a.Coprime b := by simpa [b] using hdcp
  have ha3cp : a.Coprime 3 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm a 3, Nat.gcd_rec, ha3]
    decide
  have haccp : a.Coprime c := by
    have h := ha3cp.mul_right habcp
    rw [← hc] at h
    simpa using h
  have hbccp : b.Coprime c := by
    have h' : b.Coprime (c-b) := by
      rw [show c-b = b+(b-a) by omega]
      exact Nat.coprime_self_add_right.mpr ((Nat.coprime_self_sub_right (Nat.le_of_lt hb)).2 habcp.symm)
    exact (Nat.coprime_sub_self_right (show b ≤ c by omega)).1 h'
  have hsmall : c < a*b-a-b := by
    have := Nat.mul_le_mul_right b (show 5 ≤ a by omega)
    omega
  have hgen : ¬ ∃ x y : ℕ, c = a*x+b*y := by
    rintro ⟨x,y,he⟩
    have hy : y ≤ 2 := by nlinarith
    have eq : a*(x+1) = b*(3-y) := by
      rw [Nat.mul_sub_left_distrib]
      have hh := Nat.sub_add_cancel (Nat.mul_le_mul_left b (show y ≤ 3 by omega))
      nlinarith
    have hv : a ∣ 3-y := habcp.dvd_of_dvd_mul_left ⟨x+1, by rw [eq]⟩
    have := Nat.le_of_dvd (show 0 < 3-y by omega) hv
    omega
  have hs : (initial a b c).val = 3 := by
    have he : (bez d a).val.1 * (c : ℤ) =
        3 + (a : ℤ)*(3*(bez d a).val.1-3*(bez d a).val.2-(bez d a).val.1) := by
      have hcc : (c : ℤ) = 2*(a : ℤ)+3*(d : ℤ) := by dsimp [c]
      rw [hcc]
      linear_combination 3*hval
    have hh : (3 : ℤ) % (a : ℤ) = 3 := Int.emod_eq_of_lt (by omega) (by omega)
    change (((bez (b-a) a).val.1 * (c : ℤ)) % (a : ℤ)).toNat = 3
    rw [hdab, he, Int.add_mul_emod_self_left, hh]
    decide
  have hinit : (initial a b c).cost = 5*(2*n+4)+9 := by
    change 1+((bez (b-a) a).cost+(1+(1+0))) = _
    rw [hdab,hcost]
    omega
  have hf : ThreeGap a b c f := gap a b c m ham (by omega) hb hm habcp
  have htop : max (c*m) (2*b+c*(m-1)) = c*m := by
    apply max_eq_left
    have hr : c*(m-1)+c = c*m := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hcorner : (corners a b c 3 2 1 (m+1)).val = f := by
    change max (b*(3-2-1)+c*(m+1-1)) (b*(3-1)+c*(m+1-1-1))-a = _
    simp only [Nat.reduceSub, Nat.mul_zero, zero_add, Nat.add_sub_cancel]
    rw [mul_comm b 2,htop]
  have hrod : (rodseth a b c).val = some f := by
    change (rodStep a b c (initial a b c).val).val = _
    rw [hs]
    have hq : (a+2)/3 = m+1 := by omega
    have ht : (m+1)*3-a = 2 := by omega
    have hp : c < b*3 := by omega
    have hn : b*2 ≤ c*(m+1) := by nlinarith
    change (if decide (c < b*3) && decide (b*(((a+3-1)/3)*3-a) ≤ c*((a+3-1)/3))
      then some (corners a b c 3 (((a+3-1)/3)*3-a) 1 ((a+3-1)/3)).val else none) = _
    rw [show a+3-1 = a+2 by omega, hq, ht]
    simp [hp,hn,hcorner]
  have hgreen : (greenberg a b c).val = some f := by
    change (greenStep a b c (initial a b c).val).val = _
    rw [hs]
    have ht : (b*3-c)/a = 1 := by
      rw [show b*3-c = a by omega, Nat.div_self (by omega)]
    have hg : (3*(b-m)-1)/(b-m) = 2 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hp : 3*m+1-(2+1)*m = 1 := by omega
    have hpn : 3*m+1-2*m = m+1 := by omega
    have hstop : 1 ≤ 3*(b-m) := by omega
    simp [greenStep, tick, ht, ha3, show a/3 = m by rfl, hg, hp, hpn, hstop,
      hcorner, bind, pure]
  refine ⟨a,b,c,f,by omega,hb,by omega,habcp,haccp,hbccp,hsmall,hgen,hc,ha3,hf,?_,
    hrod,hgreen,rfl,?_,?_⟩
  · change (if decide (a+c=3*b) && decide (a%3=1) then some (c*(a/3)-a) else none) = _
    simp [hc,ha3,f,m]
  · change n*8 < (initial a b c).cost + _
    rw [hinit]
    omega
  · change n*8 < (initial a b c).cost + _
    rw [hinit]
    omega
