import Fan.FoldWord

/-! Pairs of words with the same sequence of directions. -/

noncomputable section
namespace Fan
open Ustimenko

variable {F : Type*} [Field F]

inductive Together (τ σ : F → F) : Frame F → Frame F → Prop
  | start : Together τ σ (identityFrame F) (identityFrame F)
  | upper {w v : Frame F} (h : Together τ σ w v) (x : F) :
      Together τ σ (w.upper x) (v.upper (τ x))
  | lower {w v : Frame F} (h : Together τ σ w v) (x : F) :
      Together τ σ (w.lower x) (v.lower (σ x))

def Respects (r : ℕ) (τ σ : F → F) : Prop :=
  ∀ {u v w z : Frame F}, Together τ σ u v → Together τ σ w z →
    Seen r true u w → Seen r false v z

def bracket (u v : Frame F) : Frame F :=
  ((u.product v).product (revMat u)).product (revMat v)

end Fan
