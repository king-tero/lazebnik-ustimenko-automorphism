import Fan.Basic

noncomputable section
namespace Fan
open Ustimenko PowerSeries

variable {F : Type*} [Field F]

def EqualFlag (k : ℕ) (u v : Frame F) : Prop :=
  ∀ p, u.endpt k p = v.endpt k p

def FlagJet (k : ℕ) (u v : Frame F) : Prop :=
  (∀ j, 4*j ≤ k+2 → coeff j u.a = coeff j v.a) ∧
  (∀ j, 4*j ≤ k → coeff j u.b = coeff j v.b) ∧
  (∀ j, 4*j ≤ k+5 → coeff j u.c = coeff j v.c) ∧
  (∀ j, 4*j ≤ k+3 → coeff j u.d = coeff j v.d)

end Fan
