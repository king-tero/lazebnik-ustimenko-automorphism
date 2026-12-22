import Fan.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-! At odd r a symmetric normalized last row violates the short word bound. -/

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F] [CharP F 2] {r : ℕ}

private theorem agree_square {f : PowerSeries F}
    (j : ℕ) (h : coeff (2*j) (f^2) = coeff (2*j) 1) :
    coeff j f = coeff j 1 := by
  apply frobenius_inj F 2
  have hh : ∀ p : PowerSeries F, coeff (2*j) (p^2) = frobenius F 2 (coeff j p) := by
    intro p
    rw [← PowerSeries.map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul]
  rw [← hh, ← hh, one_pow, h]

theorem exclude_symmetric (hr : 3 ≤ r) (ho : r % 2 = 1)
    {E : Frame F} {l : List F} {s m u : F} (hl : Good r l)
    (h : Acts r E (beam s l) s m u) (hc : E.c = 0) (ha : E.a = E.d) : False := by
  have c : (beam s l).c = C u * X^r := by rw [h.Cc, hc, zero_add]
  have d : (beam s l).d = E.d := by rw [h.D, hc, mul_zero, add_zero]
  have de := h.det
  rw [Frame.det, c, d, h.A, ha] at de
  have hs : E.d^2 = 1 + X^r * ((beam s l).b * C u - C (s*u) * E.d) := by
    linear_combination de
  have he := hl.1
  have len : (s::l).length = 2*r := by simp only [List.length_cons]; omega
  apply no_short_word (N := r+1) (by omega) (s::l) (by omega) (by omega)
    (by omega) hl.2
  change Frame.SameBottom (r+1) (beam s l) (identityFrame F)
  constructor
  · intro j hj
    rw [c, mul_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
    simp [identityFrame]
  · intro j hj
    rw [d]
    change coeff j E.d = coeff j 1
    apply agree_square
    rw [hs, map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

end Fan
