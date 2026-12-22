import Fan.Visible
import Fan.Series
import Fan.Multiply
import Fan.Fold

/-! Matching diagonals give a relation that is lost on reversal. -/

namespace Fan
open Ustimenko

variable {F : Type*} [Field F] [CharP F 2] {τ σ : F → F}

private theorem pair_low (ht : Function.Injective τ) (hs : Function.Injective σ)
    (ht0 : τ 0 = 0) (hs0 : σ 0 = 0)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hb1 : b ≠ 1) (j : ℕ) :
    ∃ u v e, Together τ σ u v ∧ Low (3+2*j) u (a^2*b*(1+b)) ∧
      Low (3+2*j) v e ∧ e ≠ 0 := by
  have ht1 : τ 1 ≠ 0 := ht0 ▸ ht.ne one_ne_zero
  have hs1 : σ 1 ≠ 0 := hs0 ▸ hs.ne one_ne_zero
  induction j with
  | zero =>
    have hta : τ a ≠ 0 := ht0 ▸ ht.ne ha
    have hsb : σ b ≠ 0 := hs0 ▸ hs.ne hb
    have hn : σ 1 + σ b ≠ 0 := fun hh => hb1 (hs (CharTwo.add_eq_zero.mp hh).symm)
    have h : Together τ σ (lowStart a 1 b) (lowStart (τ a) (σ 1) (σ b)) :=
      ((Together.start.lower 1).bracket (Together.start.upper a)).bracket (Together.start.lower b)
    exact ⟨_,_,_,h,by simpa only [mul_one] using low_five a 1 b,
      low_five (τ a) (σ 1) (σ b), mul_ne_zero (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ hta) hs1) hsb) hn⟩
  | succ j ih =>
    obtain ⟨u,v,e,h,hu,hv,he⟩ := ih
    have h' := h.bracket (Together.start.upper 1)
    have hu' := hu.up (by omega) h.det.1 1
    have hv' := hv.up (by omega) h.det.2 (τ 1)
    rw [show 3+2*(j+1) = 3+2*j+2 by omega]
    refine ⟨_,_,_,h'.bracket (Together.start.lower 1),?_,
      hv'.down (by omega) h'.det.2 (σ 1), ?_⟩
    · simpa only [one_pow, one_mul] using hu'.down (by omega) h'.det.1 1
    · exact mul_ne_zero (pow_ne_zero _ hs1) (mul_ne_zero (pow_ne_zero _ ht1) he)

theorem no_reversal [Fintype F] (hq : 4 ≤ Fintype.card F) {r : ℕ}
    (hr : 4 ≤ r) (ho : r%2 = 0) (ht : Function.Injective τ) (hs : Function.Injective σ)
    (ht0 : τ 0 = 0) (hs0 : σ 0 = 0) : ¬ Respects r τ σ := by
  intro respect
  obtain ⟨b,hb,hb1⟩ := exists_scalar hq
  let j := (r-4)/2
  have hr' : r = 3+2*j+1 := by dsimp [j]; omega
  rw [hr'] at respect
  obtain ⟨u,v,e,h,hu,hv,he⟩ := pair_low ht hs ht0 hs0 one_ne_zero hb hb1 j
  obtain ⟨w,z,d,g,hw,hz,-⟩ := pair_low ht hs ht0 hs0 hb hb hb1 j
  let x := (b^2)⁻¹
  have eq : 1*(1^2*b*(1+b)) = x*(b^2*b*(1+b)) := by
    dsimp [x]
    field_simp
  have vis := respect (h.bracket (Together.start.upper 1)) (g.bracket (Together.start.upper x))
    ((hu.up (by omega) h.det.1 1).hidden (hw.up (by omega) g.det.1 x) eq)
  have ht1 : τ 1 ≠ 0 := ht0 ▸ ht.ne one_ne_zero
  have hx := ht ((hv.up (by omega) h.det.2 (τ 1)).visible
    (hz.up (by omega) g.det.2 (τ x)) ht1 he vis)
  have hsq : b^2 = 1 := inv_eq_one.mp hx.symm
  apply hb1
  apply frobenius_inj F 2
  rw [frobenius_def, frobenius_def, hsq, one_pow]

end Fan
