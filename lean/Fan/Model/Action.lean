import Fan.Model.Encode

/-! Move the origin to a chosen edge without changing the action on the right. -/

noncomputable section
namespace Ustimenko

open PowerSeries
variable {F : Type*} [Field F]

namespace Frame

def product (w v : Frame F) : Frame F :=
  ⟨w.a*v.a + w.b*v.c, w.a*v.b + w.b*v.d,
   w.c*v.a + w.d*v.c, w.c*v.b + w.d*v.d⟩

@[simp] theorem product_identity (w : Frame F) : w.product (identityFrame F) = w := by
  simp [product, identityFrame]

theorem product_upper (w v : Frame F) (s : F) :
    w.product (v.upper s) = (w.product v).upper s := by
  ext1 <;> simp only [product, upper] <;> ring

theorem product_lower (w v : Frame F) (s : F) :
    w.product (v.lower s) = (w.product v).lower s := by
  ext1 <;> simp only [product, lower] <;> ring

theorem balanced_iff {w : Frame F} (hw : w.valid) :
    w.balanced ↔ coeff 1 w.det = 0 := by
  obtain ⟨ha,hc,hd⟩ := hw
  simp only [balanced, valid, det, x, m, ha, hc, hd, coeff_one_mul, map_sub]
  simp only [coeff_zero_eq_constantCoeff] at ha hc hd ⊢
  simp [ha, hc, hd]
  constructor <;> intro h <;> linear_combination h

end Frame
end Ustimenko
