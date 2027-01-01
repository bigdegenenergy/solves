import OMAStatements.S_mo_186789_c2

open MvPolynomial

private abbrev Form := ℚ × (ℚ × ℚ) × (ℚ × ℚ × ℚ)
private def lin (v : ℚ × ℚ) (y z : ℚ) := v.1*y + v.2*z
private def bin (v : ℚ × ℚ × ℚ) (y z : ℚ) := v.1*y^2 + v.2.1*y*z + v.2.2*z^2
private def form (v : Form) (x y z : ℚ) :=
  v.1*x^2 + x*lin v.2.1 y z + bin v.2.2 y z

private theorem form_add (p q : Form) (a b : ℚ) :
    ∃ v : Form, ∀ x y z, form v x y z = a*form p x y z+b*form q x y z := by
  obtain ⟨p, ⟨u,v⟩, a₁,b₁,c₁⟩ := p
  obtain ⟨q, ⟨s,t⟩, a₂,b₂,c₂⟩ := q
  refine ⟨(a*p+b*q, (a*u+b*s,a*v+b*t), a*a₁+b*a₂,a*b₁+b*b₂,a*c₁+b*c₂), ?_⟩
  intro x y z
  unfold form lin bin
  dsimp
  ring

private theorem quartic (a b c d e : ℚ)
    (h : ∀ t : ℚ, a*t^4+b*t^3+c*t^2+d*t+e=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (h₃+h₄-4*h₁-4*h₂+6*h₀)/24
  · linear_combination (h₃-h₄-2*h₁+2*h₂)/12
  · linear_combination (-h₃-h₄+16*h₁+16*h₂-30*h₀)/24
  · linear_combination (-h₃+h₄+8*h₁-8*h₂)/12
  · linear_combination h₀

private theorem expand_form (p : MvPolynomial (Fin 3) ℚ) (hp : p.IsHomogeneous 2) :
    ∃ v : Form, ∀ x y z, eval ![x,y,z] p = form v x y z := by
  classical
  have aux (s : Finset (Fin 3 →₀ ℕ)) (hs : s ⊆ p.support) :
      ∃ v : Form, ∀ x y z, eval ![x,y,z] (∑ m ∈ s, monomial m (p.coeff m)) = form v x y z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨(0,(0,0),0,0,0), by simp [form,lin,bin]⟩
    | @insert m s hm ih =>
      obtain ⟨v,hv⟩ := ih (fun i hi => hs (Finset.mem_insert_of_mem hi))
      have hd := hp.degree_eq_sum_deg_support (hs (Finset.mem_insert_self m s))
      change 2 = m.sum (fun _ n => n) at hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hd
      have hm' : ∃ w : Form, ∀ x y z,
          eval ![x,y,z] (monomial m (p.coeff m)) = form w x y z := by
        let k := p.coeff m
        have he (x y z : ℚ) : eval ![x,y,z] (monomial m k) =
            k*(x^m 0*(y^m 1*z^m 2)) := by
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          simp [mul_assoc]
        have cases₂ : (m 0=2 ∧ m 1=0 ∧ m 2=0) ∨ (m 0=1 ∧ m 1=1 ∧ m 2=0) ∨
            (m 0=1 ∧ m 1=0 ∧ m 2=1) ∨ (m 0=0 ∧ m 1=2 ∧ m 2=0) ∨
            (m 0=0 ∧ m 1=1 ∧ m 2=1) ∨ (m 0=0 ∧ m 1=0 ∧ m 2=2) := by omega
        rcases cases₂ with h|h|h|h|h|h
        · refine ⟨(k,(0,0),0,0,0), fun x y z => ?_⟩
          rw [he]; simp [h,form,lin,bin]
        · refine ⟨(0,(k,0),0,0,0), fun x y z => ?_⟩
          rw [he]; simp [h,form,lin,bin]; ring
        · refine ⟨(0,(0,k),0,0,0), fun x y z => ?_⟩
          rw [he]; simp [h,form,lin,bin]; ring
        · refine ⟨(0,(0,0),k,0,0), fun x y z => ?_⟩
          rw [he]; simp [h,form,lin,bin]
        · refine ⟨(0,(0,0),0,k,0), fun x y z => ?_⟩
          rw [he]; simp [h,form,lin,bin]; ring
        · refine ⟨(0,(0,0),0,0,k), fun x y z => ?_⟩
          rw [he]; simp [h,form,lin,bin]
      obtain ⟨w,hw⟩ := hm'
      obtain ⟨v',hv'⟩ := form_add w v 1 1
      refine ⟨v', fun x y z => ?_⟩
      rw [Finset.sum_insert hm, map_add, hw, hv, hv']
      simp
  obtain ⟨v,hv⟩ := aux p.support (fun _ h => h)
  exact ⟨v, fun x y z => (congrArg (eval ![x,y,z]) p.as_sum).trans (hv x y z)⟩

private theorem nosquare (r : ℚ) (h : r^2=2) : False := by
  have hr : (r : ℝ)^2 = 2 := by exact_mod_cast h
  have hs : Real.sqrt 2 = |(r : ℝ)| := by
    rw [← hr, Real.sqrt_sq_eq_abs]
  rw [← Rat.cast_abs] at hs
  exact irrational_sqrt_two.ne_rat _ hs

private theorem binary_factor (a b c d e f : ℚ)
    (h : ∀ y z : ℚ, y^4+z^4=(a*y^2+b*y*z+c*z^2)*(d*y^2+e*y*z+f*z^2)) :
    False := by
  have hc := quartic (1-a*d) (-a*e-b*d) (-a*f-b*e-c*d) (-b*f-c*e) (1-c*f)
    (fun t => by linear_combination h t 1)
  obtain ⟨had, hae, haf, hbf, hcf⟩ := hc
  have ha : a ≠ 0 := by intro ha; simp [ha] at had
  have hc : c ≠ 0 := by intro hc; simp [hc] at hcf
  have hd : d = 1/a := by apply (eq_div_iff ha).2; linarith only [had]
  have hf : f = 1/c := by apply (eq_div_iff hc).2; linarith only [hcf]
  have he : e = -b/a^2 := by
    apply (eq_div_iff (pow_ne_zero 2 ha)).2
    rw [hd] at hae
    field_simp [ha] at hae
    linear_combination -hae
  rw [hf, he] at hbf
  rw [hd, hf, he] at haf
  field_simp [ha,hc] at hbf haf
  have hmul : b*(a^2-c^2)=0 := by linear_combination -hbf
  rcases mul_eq_zero.mp hmul with hb | hh
  · rw [hb] at haf
    have hh : a*(a^2+c^2)=0 := by linear_combination -haf
    nlinarith [(mul_eq_zero.mp hh).resolve_left ha, sq_pos_of_ne_zero ha, sq_nonneg c]
  · have hh' : (a-c)*(a+c)=0 := by linear_combination hh
    rcases mul_eq_zero.mp hh' with h | h
    · have hca : c=a := by linarith
      rw [hca] at haf
      have hh : a*(b^2-2*a^2)=0 := by linear_combination haf
      apply nosquare (b/a)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 ha)]
      linarith [(mul_eq_zero.mp hh).resolve_left ha]
    · have hca : c = -a := by linarith
      rw [hca] at haf
      have hh : a*(b^2+2*a^2)=0 := by linear_combination -haf
      nlinarith [mul_eq_zero.mp hh |>.resolve_left ha, sq_pos_of_ne_zero ha, sq_nonneg b]

private theorem binary_square (k t a b c : ℚ) (hk : k ≠ 0)
    (h : ∀ y z : ℚ, y^4+z^4=k^2/4*(y+t*z)^4-k*(a*y^2+b*y*z+c*z^2)^2) : False := by
  have hh := quartic (1-k^2/4+k*a^2) (-4*t+k*2*a*(b-2*a*t))
    (6*t^2+k*((b-2*a*t)^2+2*a*(a*t^2-b*t+c)))
    (-4*t^3+2*k*(b-2*a*t)*(a*t^2-b*t+c))
    (t^4+1+k*(a*t^2-b*t+c)^2)
    (fun v => by linear_combination h (v-t) 1)
  generalize hB : b-2*a*t = B at hh
  generalize hC : a*t^2-b*t+c = C at hh
  obtain ⟨h₄,h₃,h₂,h₁,h₀⟩ := hh
  have hneg : k < 0 := by
    by_contra! hn
    nlinarith [mul_nonneg hn (sq_nonneg C), sq_nonneg (t^2)]
  by_cases ht : t=0
  · subst t
    have hC : C ≠ 0 := by intro hC; simp [hC] at h₀
    have hB : B = 0 := by
      have hh : (2*k*B)*C=0 := by linear_combination h₁
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hC) with h | h
      · linarith
      · exact h
    rw [hB] at h₂
    have hh : (2*k*a)*C=0 := by linear_combination h₂
    have ha : a=0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hC) with h | h
      · linarith
      · exact h
    have hh : (k-2)*(k+2)=0 := by
      rw [ha] at h₄
      linear_combination -4*h₄
    have hk₂ : k = -2 := by rcases mul_eq_zero.mp hh with h | h <;> linarith
    rw [hk₂] at h₀
    exact nosquare (2*C) (by linear_combination -2*h₀)
  · have hB : B ≠ 0 := by
      intro h
      rw [h] at h₁
      exact (pow_ne_zero 3 ht) (by linarith)
    have hAC : a*t^2=C := by
      apply (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hk) hB))
      linear_combination t^2*h₃-h₁
    have ha : a ≠ 0 := by
      intro h
      have hC : C=0 := by simpa [h] using hAC.symm
      simp [hC] at h₀
      nlinarith [sq_nonneg (t^2)]
    have hu : (k*a^2+1)*(k*a^2+2)*t^2=0 := by
      linear_combination (k*a^2/2)*h₂ - (k*a*B+2*t)/4*h₃ +
        (k^2*a^3)*hAC
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (pow_ne_zero 2 ht)) with hu | hu
    · rw [← hAC] at h₀
      have hh : (1 : ℚ) = 0 := by linear_combination h₀ - t^4*hu
      norm_num at hh
    · nlinarith [sq_nonneg k]

private theorem normalize_forms (r p q : Form)
    (h : ∀ x y z, x^4+y^4+z^4=(form r x y z)^2+form p x y z*form q x y z) :
    ∃ r' p' q' : Form, r'.1=1 ∧ p'.1=0 ∧ q'.1=0 ∧
      ∀ x y z, x^4+y^4+z^4=(form r' x y z)^2+form p' x y z*form q' x y z := by
  have at_axis (v : Form) : form v 1 0 0 = v.1 := by simp [form,lin,bin]
  wlog hr : r.1 ≠ -1 generalizing r
  · obtain ⟨r',hr'⟩ := form_add r r (-1) 0
    have hh := hr' 1 0 0
    simp only [at_axis] at hh
    apply this r' (fun x y z => by rw [hr']; linear_combination h x y z) (by push_neg at hr; linarith)
  have hnorm : r.1^2+p.1*q.1=1 := by simpa [at_axis] using (h 1 0 0).symm
  have hd : 1+r.1 ≠ 0 := by intro hd; apply hr; linarith
  obtain ⟨s,hs⟩ := form_add p q (q.1/2) (p.1/2)
  obtain ⟨r',hr'⟩ := form_add r s r.1 1
  obtain ⟨v,hv⟩ := form_add r r' 1 1
  obtain ⟨p',hp'⟩ := form_add p v 1 (-p.1/(1+r.1))
  obtain ⟨q',hq'⟩ := form_add q v 1 (-q.1/(1+r.1))
  have hr₁ : r'.1=1 := by
    rw [← at_axis r',hr',hs,at_axis,at_axis,at_axis]
    linear_combination hnorm
  have hv₁ : form v 1 0 0 = 1+r.1 := by rw [hv,at_axis,at_axis,hr₁]; ring
  refine ⟨r',p',q',hr₁,?_,?_,?_⟩
  · rw [← at_axis p',hp',at_axis,hv₁]; field_simp <;> ring
  · rw [← at_axis q',hq',at_axis,hv₁]; field_simp <;> ring
  intro x y z
  rw [hp',hq',hv,hr',hs]
  rw [h x y z]
  generalize form r x y z = R
  generalize form p x y z = P
  generalize form q x y z = Q
  field_simp
  linear_combination -4*(((1+r.1)*R+(q.1*P+p.1*Q)/2)^2)*hnorm

private theorem reduce_binary (l m : ℚ × ℚ) (a b : ℚ × ℚ × ℚ)
    (hx : ∀ y z, lin l y z*bin b y z+lin m y z*bin a y z=0)
    (hf : ∀ y z, y^4+z^4=(lin l y z*lin m y z)^2/4+bin a y z*bin b y z) : False := by
  wlog hl : l.1 ≠ 0 generalizing l m a b
  · push_neg at hl
    by_cases hz : l.2=0
    · apply binary_factor a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
      intro y z
      simpa [lin,bin,hl,hz] using hf y z
    · apply this (l.2,l.1) (m.2,m.1) (a.2.2,a.2.1,a.1) (b.2.2,b.2.1,b.1)
      · intro y z
        unfold lin bin at *
        dsimp
        linear_combination hx z y
      · intro y z
        unfold lin bin at *
        dsimp
        linear_combination hf z y
      · exact hz
  let t := l.2/l.1
  have ht : l.1*t=l.2 := by dsimp [t]; field_simp
  have hL (y z : ℚ) : lin l y z=l.1*(y+t*z) := by
    unfold lin
    linear_combination -z*ht
  have hA : bin a (-t) 1 ≠ 0 := by
    intro hA
    have hh := hf (-t) 1
    rw [hL,hA] at hh
    nlinarith [sq_nonneg (t^2)]
  have hm : m.1*t=m.2 := by
    have hk := hx (-t) 1
    rw [hL] at hk
    have hh : (m.2-m.1*t)*bin a (-t) 1=0 := by
      unfold lin at hk
      linear_combination hk
    linarith [(mul_eq_zero.mp hh).resolve_right hA]
  have hM (y z : ℚ) : lin m y z=m.1*(y+t*z) := by
    unfold lin
    linear_combination -z*hm
  have hb (z : ℚ) : l.1*bin b (1-t*z) z + m.1*bin a (1-t*z) z=0 := by
    have hh := hx (1-t*z) z
    rw [hL,hM] at hh
    linear_combination hh
  have hB (y z : ℚ) : l.1*bin b y z+m.1*bin a y z=0 := by
    have h₀ := hb 0
    have h₁ := hb 1
    have h₂ := hb (-1)
    unfold bin at *
    linear_combination ((y+t*z)^2-z^2)*h₀+(z^2+(y+t*z)*z)/2*h₁+(z^2-(y+t*z)*z)/2*h₂
  have hm₁ : m.1 ≠ 0 := by
    intro hm₁
    have hh := hf 1 0
    have hb₀ := hB 1 0
    rw [hM,hm₁] at hh
    rw [hm₁,zero_mul,add_zero] at hb₀
    rw [(mul_eq_zero.mp hb₀).resolve_left hl] at hh
    norm_num at hh
  apply binary_square (m.1*l.1) t (a.1/l.1) (a.2.1/l.1) (a.2.2/l.1) (mul_ne_zero hm₁ hl)
  intro y z
  have hh := hf y z
  rw [hL,hM] at hh
  have hbb : bin b y z = -(m.1*bin a y z)/l.1 := by
    apply (eq_div_iff hl).2
    linear_combination hB y z
  rw [hbb] at hh
  unfold bin at *
  field_simp at hh ⊢
  linear_combination hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186789_c2.main) := by
  rintro ⟨Q,R,S,hQ,hR,hS,h⟩
  obtain ⟨q,hq⟩ := expand_form Q hQ
  obtain ⟨r,hr⟩ := expand_form R hR
  obtain ⟨s,hs⟩ := expand_form S hS
  obtain ⟨p,hp⟩ := form_add q q (-1) 0
  have hid (x y z : ℚ) : x^4+y^4+z^4=(form r x y z)^2+form p x y z*form s x y z := by
    have hh := congrArg (eval ![x,y,z]) h
    simp [hq,hr,hs,eval_X] at hh
    rw [hp]
    linear_combination hh
  obtain ⟨r',p',s',hr',hp',hs',hh⟩ := normalize_forms r p s hid
  have axes (y z : ℚ) := quartic 0 (-2*lin r'.2.1 y z)
      (-((lin r'.2.1 y z)^2+2*bin r'.2.2 y z+lin p'.2.1 y z*lin s'.2.1 y z))
      (-(2*lin r'.2.1 y z*bin r'.2.2 y z+lin p'.2.1 y z*bin s'.2.2 y z+
        lin s'.2.1 y z*bin p'.2.2 y z))
      (y^4+z^4-(bin r'.2.2 y z)^2-bin p'.2.2 y z*bin s'.2.2 y z)
      (fun x => by
        have hxy := hh x y z
        unfold form at hxy
        rw [hr',hp',hs'] at hxy
        linear_combination hxy)
  apply reduce_binary p'.2.1 s'.2.1 p'.2.2 s'.2.2
  · intro y z
    obtain ⟨_,h₃,_,h₁,_⟩ := axes y z
    have hlin : lin r'.2.1 y z=0 := by linarith
    rw [hlin] at h₁
    linarith
  · intro y z
    obtain ⟨_,h₃,h₂,_,h₀⟩ := axes y z
    have hlin : lin r'.2.1 y z=0 := by linarith
    rw [hlin] at h₂
    have hbin : bin r'.2.2 y z = -(lin p'.2.1 y z*lin s'.2.1 y z)/2 := by linarith
    rw [hbin] at h₀
    linear_combination h₀
