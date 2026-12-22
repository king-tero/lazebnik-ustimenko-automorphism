import Fan.Bound
import Fan.Obstruct

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F] {r : ℕ}

private def Mirror (w v : Frame F) : Prop :=
  v.a = w.d ∧ v.d = w.a ∧ v.c = X*w.b ∧ w.c = X*v.b

private theorem mirror_step {w v : Frame F} (h : Mirror w v) (p : Bool) (s : F) :
    Mirror (w.step p s) (v.step (!p) s) := by
  rcases h with ⟨ha,hd,hc,hb⟩
  cases p <;> simp [Mirror, Frame.step, Frame.upper, Frame.lower, ha, hd, hc, hb] <;>
    ring_nf <;> simp

private theorem mirror_word {w v : Frame F} (h : Mirror w v) (p : Bool) (l : List F) :
    Mirror (w.word p l) (v.word (!p) l) := by
  induction l generalizing w v p with
  | nil => exact h
  | cons s l ih => exact ih (mirror_step h p s) (!p)

private theorem first_relation (hr : 3 ≤ r) {E : Frame F} (hc : E.c=0)
    {s m u a : F} {l : List F} (hl : Good r (a::l))
    (hp : Acts r E (beam s (a::l)) s m u) :
    a * coeff (r-1) E.a = u := by
  have hlen := hl.1
  have hll : l.length = 2*(r-1) := by simp at hlen; omega
  have hm := mirror_word (w := identityFrame F) (v := identityFrame F)
    (by simp [Mirror, identityFrame]) true l
  have hal : coeff (r-1) ((identityFrame F).word true l).a = l.prod := by
    rw [← hm.2.1]
    exact tail_dtop hll
  have he : (beam s (a::l)).a = ((identityFrame F).word true l).a +
      C s * (beam s (a::l)).c := by
    have hpw' := Frame.product_word ((identityFrame F).lower a)
      (identityFrame F) true l
    simp only [Frame.product_identity] at hpw'
    have hbeam : beam s (a::l) = ((identityFrame F).upper s).product
        (((identityFrame F).lower a).word true l) := by
      rw [Frame.product_word]
      simp [beam, Frame.word, Frame.step, Frame.product, Frame.upper, Frame.lower,
        identityFrame, mul_comm, mul_left_comm]
    rw [hbeam, ← hpw']
    simp [Frame.product, Frame.upper, Frame.lower, identityFrame]
  have hcoef : coeff (r-1) E.a = l.prod := by
    have ha := congrArg (coeff (r-1)) hp.A
    have hc' := congrArg (coeff (r-1)) hp.Cc
    simp [hc, show r-1 ≠ r by omega] at hc'
    rw [he] at ha
    simp only [map_add, coeff_C_mul] at ha
    rw [hc', mul_zero, add_zero, hal] at ha
    simpa only [map_add, coeff_C_mul, coeff_X_pow,
      ite_eq_right (show r-1 ≠ r by omega), mul_zero, add_zero] using ha.symm
  have hu := congrArg (coeff r) hp.Cc
  simp [hc] at hu
  have ht := tail_top (l := a::l) (r := r) (by simp; omega)
  have hb : (beam s (a::l)).c = ((identityFrame F).word false (a::l)).c := by
    have hw := Frame.product_word ((identityFrame F).upper s) (identityFrame F)
      false (a::l)
    rw [Frame.product_identity] at hw
    have heq : beam s (a::l) = ((identityFrame F).upper s).word false (a::l) := rfl
    rw [heq, ← hw]
    simp [Frame.product, Frame.upper, identityFrame]
  rw [hb, ht] at hu
  simpa [hcoef] using hu

private theorem det_relation [CharP F 2] {E W : Frame F} (hc : E.c=0)
    (ha : E.a=E.d) {s m u : F} (hp : Acts r E W s m u) :
    E.d*E.d + C u * (X^r * (E.b + C (m+s)*E.d)) = 1 := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have hd := hp.det
  rw [Frame.det, hp.A, hp.B, hp.Cc, hp.D, hc, ha] at hd
  simp only [map_add, map_mul, CharTwo.sub_eq_add] at hd ⊢
  linear_combination hd

theorem same_parameters [CharP F 2] (hr : 3 ≤ r) {E : Frame F}
    (_hb : Box r E) (hc : E.c=0) (ha : E.a=E.d)
    {s t m n u v a b : F} {l h : List F}
    (hl : Good r (a::l)) (hh : Good r (b::h))
    (hp : Acts r E (beam s (a::l)) s m u)
    (hq : Acts r E (beam t (b::h)) t n v) : a=b ∧ m+s = n+t := by
  have hd : coeff (r-1) E.d ≠ 0 := by
    simpa [hp.D, hc] using hp.lead
  have lp := hp.link
  have lq := hq.link
  simp only [hp.B, hp.D, hq.B, hq.D, hc, ha, mul_zero, add_zero,
    map_add, coeff_C_mul] at lp lq
  have hs : m+s=n+t := by
    apply mul_right_cancel₀ hd
    linear_combination (norm := (ring_nf; simp [show (2 : F) = 0 from CharP.cast_eq_zero _ 2])) lp - lq
  have hdp : E.d*E.d ≠ 1 := by
    intro hz
    have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
    have he : (E.d-1)*(E.d-1)=0 := by
      linear_combination (norm := (ring_nf; simp [show (2 : PowerSeries F) = 0 from CharP.cast_eq_zero _ 2])) hz
    have he' : E.d=1 := sub_eq_zero.mp ((mul_eq_zero.mp he).elim id id)
    apply hd
    simp [he', show r-1 ≠ 0 by omega]
  let Z := X^r * (E.b + C (m+s)*E.d)
  have dp : E.d*E.d + C u * Z = 1 := det_relation hc ha hp
  have dq : E.d*E.d + C v * Z = 1 := by
    simpa only [Z, hs] using det_relation hc ha hq
  have hz : Z ≠ 0 := by
    intro hz
    apply hdp
    simpa [hz] using dp
  have huv : u=v := by
    have he : C u * Z = C v * Z := add_left_cancel (dp.trans dq.symm)
    have he' := congrArg (coeff 0) (mul_right_cancel₀ hz he)
    simpa using he'
  have hap := first_relation hr hc hl hp
  have haq := first_relation hr hc hh hq
  rw [ha] at hap haq
  refine ⟨mul_right_cancel₀ hd (hap.trans (huv.trans haq.symm)), hs⟩

end Fan
