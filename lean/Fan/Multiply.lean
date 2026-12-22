import Fan.Together

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

namespace Together

theorem product {τ σ : F → F} {u v w z : Frame F}
    (h : Together τ σ u v) (g : Together τ σ w z) :
    Together τ σ (u.product w) (v.product z) := by
  induction g with
  | start => simpa using h
  | upper g x ih => simpa only [Frame.product_upper] using ih.upper x
  | lower g x ih => simpa only [Frame.product_lower] using ih.lower x

theorem rev {τ σ : F → F} {u v : Frame F} (h : Together τ σ u v) :
    Together τ σ (revMat u) (revMat v) := by
  have eu (w : Frame F) (x : F) :
      revMat (w.upper x) = ((identityFrame F).upper x).product (revMat w) := by
    ext1 <;> simp [Fan.revMat, Frame.product, Frame.upper, identityFrame]
  have el (w : Frame F) (x : F) :
      revMat (w.lower x) = ((identityFrame F).lower x).product (revMat w) := by
    ext1 <;> simp [Fan.revMat, Frame.product, Frame.lower, identityFrame] <;> ring
  induction h with
  | start => exact Together.start
  | upper h x ih => rw [eu, eu]; exact (Together.start.upper x).product ih
  | lower h x ih => rw [el, el]; exact (Together.start.lower x).product ih

theorem bracket {τ σ : F → F} {u v w z : Frame F}
    (h : Together τ σ u v) (g : Together τ σ w z) :
    Together τ σ (Fan.bracket u w) (Fan.bracket v z) :=
  ((h.product g).product h.rev).product g.rev

theorem det {τ σ : F → F} {u v : Frame F} (h : Together τ σ u v) :
    u.det = 1 ∧ v.det = 1 := by
  have eu (w : Frame F) (x : F) : (w.upper x).det = w.det := by
    simp only [Frame.upper, Frame.det]; ring
  have el (w : Frame F) (x : F) : (w.lower x).det = w.det := by
    simp only [Frame.lower, Frame.det]; ring
  induction h with
  | start => simp [Frame.det, identityFrame]
  | upper h x ih => simpa only [eu] using ih
  | lower h x ih => simpa only [el] using ih

end Together
end Fan
