import Fan.Basic

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F] {r : ℕ}

private theorem affine_nonzero {a b : F} (h : ∀ x : F, a + x*b ≠ 0) : b = 0 := by
  by_contra hb
  exact h (-a/b) (by field_simp; ring)

private theorem shift_coeff (r j : ℕ) (u : F) (p : PowerSeries F) :
    coeff (j+r) (C u * X^r * p) = u * coeff j p := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul]

private theorem below_mul_top (hr : 1 ≤ r) {p q : PowerSeries F}
    (hp : Below r p) (hq : Below r q) :
    coeff (2*r-2) (p*q) = coeff (r-1) p * coeff (r-1) q := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (r-1,r-1)
  · intro ij hij hne
    have hs := Finset.mem_antidiagonal.mp hij
    have hbig : r ≤ ij.1 ∨ r ≤ ij.2 := by
      by_contra hh
      push Not at hh
      apply hne
      exact Prod.ext (by omega) (by omega)
    rcases hbig with ha | hb
    · rw [hp _ ha, zero_mul]
    · rw [hq _ hb, mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_antidiagonal.mpr (by dsimp; omega)))

private def Q (E : Frame F) (s m : F) : PowerSeries F :=
  E.b + C m * E.a + C s * E.d + C (s*m) * E.c

private theorem qcoeff (E : Frame F) (s m : F) (j : ℕ) :
    coeff j (Q E s m) = coeff j E.b + m*coeff j E.a +
      s*coeff j E.d + s*m*coeff j E.c := by
  simp only [Q, map_add, coeff_C_mul]

private theorem acts_eq [CharP F 2] {E W : Frame F} {s m u : F} (h : Acts r E W s m u) :
    E.a*E.d + E.b*E.c - 1 = C u * X^r * Q E s m := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have hd := h.det
  rw [Frame.det, h.A, h.B, h.Cc, h.D] at hd
  simp only [CharTwo.sub_eq_add] at hd ⊢
  unfold Q
  simp only [map_mul] at hd ⊢
  linear_combination (norm := (ring_nf; simp [show (2 : PowerSeries F) = 0 from CharP.cast_eq_zero _ 2])) hd

private theorem acts_lead {E W : Frame F} {s m u : F}
    (h : Acts r E W s m u) :
    coeff (r-1) E.d + m*coeff (r-1) E.c ≠ 0 ∧
    coeff (r-1) E.b + m*coeff (r-1) E.a =
      s*(coeff (r-1) E.d + m*coeff (r-1) E.c) := by
  constructor
  · simpa only [h.D, map_add, coeff_C_mul] using h.lead
  · simpa only [h.B, h.D, map_add, coeff_C_mul] using h.link

private theorem acts_next (hr : 3 ≤ r) {E W : Frame F} {s m u : F}
    (hc : coeff (r-1) E.c = 0) (h : Acts r E W s m u) :
    coeff (r-2) E.d + m*coeff (r-2) E.c ≠ 0 := by
  have hz : coeff (r-1) W.c = 0 := by
    rw [h.Cc, map_add, hc]
    simp [coeff_C_mul, coeff_X_pow, show r-1 ≠ r by omega]
  simpa only [h.D, map_add, coeff_C_mul] using h.next hz

theorem force_diagonal [CharP F 2] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (hr : 3 ≤ r) {E : Frame F} (h : Box r E)
    (hs : ∀ s : F, ∃ m u W, Acts r E W s m u)
    (hm : ∀ m : F, ∃ s u W, Acts r E W s m u) :
    E.c = 0 ∧ E.a = E.d := by
  classical
  let a := coeff (r-1) E.a
  let b := coeff (r-1) E.b
  let d := coeff (r-1) E.d
  have hc : coeff (r-1) E.c = 0 := by
    apply affine_nonzero
    intro m
    obtain ⟨s,u,W,hw⟩ := hm m
    exact (acts_lead hw).1
  have hd : d ≠ 0 := by
    obtain ⟨s,u,W,hw⟩ := hm 0
    simpa [d] using (acts_lead hw).1
  have ha : a ≠ 0 := by
    intro hz
    obtain ⟨m,u,W,hw⟩ := hs ((b+1)/d)
    have he := (acts_lead hw).2
    change b + m*a = ((b+1)/d)*(d+m*coeff (r-1) E.c) at he
    rw [hz,hc] at he
    field_simp at he
    apply hd
    linear_combination -he
  have hc' : coeff (r-2) E.c = 0 := by
    apply affine_nonzero
    intro m
    obtain ⟨s,u,W,hw⟩ := hm m
    exact acts_next hr hc hw
  let t : F → F := fun m => (b+m*a)/d
  let P := a*d
  have hp : P ≠ 0 := mul_ne_zero ha hd
  let R := E.a*E.d+E.b*E.c-1
  have htop : coeff ((r-2)+r) R = P := by
    have hn : (r-2)+r = 2*r-2 := by omega
    simp only [R, hn, map_sub, map_add, below_mul_top (by omega : 1 ≤ r) h.A h.D,
      below_mul_top (by omega : 1 ≤ r) h.B h.Cc, hc, mul_zero, add_zero,
      coeff_one, ite_eq_right (by omega : 2*r-2 ≠ 0), sub_zero]
    rfl
  have rel : ∀ m : F, ∃ u : F, u ≠ 0 ∧
      ∀ j, coeff (j+r) R = u * (coeff j E.b + m*coeff j E.a +
        t m * coeff j E.d + t m*m*coeff j E.c) := by
    intro m
    obtain ⟨s,u,W,hw⟩ := hm m
    have he := (acts_lead hw).2
    change b + m*a = s*(d+m*coeff (r-1) E.c) at he
    have ht : s = t m := by
      dsimp [t]
      apply (eq_div_iff hd).mpr
      simpa [hc] using he.symm
    refine ⟨u,hw.u_ne,?_⟩
    intro j
    have hh := congrArg (coeff (j+r)) (acts_eq hw)
    rw [shift_coeff, qcoeff, ht] at hh
    exact hh
  let v := coeff (r-2) E.b + (b/d)*coeff (r-2) E.d
  let w := coeff (r-2) E.a + (a/d)*coeff (r-2) E.d
  have eqn (m : F) : coeff (r-2) E.b + m*coeff (r-2) E.a +
      t m*coeff (r-2) E.d + t m*m*coeff (r-2) E.c = v+m*w := by
    dsimp [t,v,w]
    rw [hc']
    ring
  have hw : w = 0 := by
    apply affine_nonzero
    intro m hz
    obtain ⟨u,hu,he⟩ := rel m
    have hh := he (r-2)
    rw [htop,eqn,hz,mul_zero] at hh
    exact hp hh
  have hv : v ≠ 0 := by
    obtain ⟨u,hu,he⟩ := rel 0
    have hh := he (r-2)
    rw [htop,eqn,zero_mul,add_zero] at hh
    intro hz
    rw [hz,mul_zero] at hh
    exact hp hh
  have equal (m : F) (j : ℕ) :
      coeff j E.b + m*coeff j E.a + t m*coeff j E.d + t m*m*coeff j E.c =
      coeff j E.b + t 0*coeff j E.d := by
    obtain ⟨u,hu,he⟩ := rel m
    obtain ⟨u₀,hu₀,he₀⟩ := rel 0
    have eu := he (r-2)
    have ez := he₀ (r-2)
    rw [htop,eqn,hw,mul_zero,add_zero] at eu ez
    have huu : u = u₀ := mul_right_cancel₀ hv (eu.symm.trans ez)
    have ej := he j
    have ej₀ := he₀ j
    rw [huu] at ej
    have hh := mul_left_cancel₀ hu₀ (ej.symm.trans ej₀)
    simpa only [zero_mul,mul_zero,add_zero] using hh
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0,1} : Finset F)) (t := Finset.univ) (by simp; omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  have hz0 : z ≠ 0 := hz.1
  have hz1 : z ≠ 1 := hz.2
  have allc (j : ℕ) : coeff j E.c = 0 ∧ coeff j E.a = (a/d)*coeff j E.d := by
    have e1 := equal 1 j
    have ez := equal z j
    dsimp [t] at e1 ez
    have ec : z*(z-1)*(a/d)*coeff j E.c = 0 := by
      linear_combination ez - z*e1
    have hcj : coeff j E.c = 0 := by
      exact (mul_eq_zero.mp ec).resolve_left (mul_ne_zero
        (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (div_ne_zero ha hd))
    constructor
    · exact hcj
    · rw [hcj] at e1
      linear_combination (norm := (ring_nf; simp [show (2 : F) = 0 from CharP.cast_eq_zero _ 2])) e1
  have had : a/d = 1 := by
    have hh := (allc 0).2
    rw [h.valid.1,h.valid.2.2,mul_one] at hh
    exact hh.symm
  constructor
  · ext j
    simpa using (allc j).1
  · ext j
    simpa [had] using (allc j).2

end Fan
