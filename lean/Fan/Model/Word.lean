import Fan.Model.Action
import Fan.Model.Finite

/-!
Alternating updates on a marked edge. After changing variables from t to X²
the upper right entry has an extra factor X and the lower left is divided by X.
The precision of these two entries therefore differs by one coefficient.
-/

noncomputable section
namespace Ustimenko
open PowerSeries
variable {F : Type*} [Field F]

namespace Frame

def step (w : Frame F) (u : Bool) (s : F) : Frame F :=
  if u then w.upper s else w.lower s

def word (w : Frame F) (u : Bool) : List F → Frame F
  | [] => w
  | s :: l => (w.step u s).word (!u) l

def SameBottom (N : ℕ) (w v : Frame F) : Prop :=
  (∀ j, 2*j ≤ N → coeff j w.c = coeff j v.c) ∧
  (∀ j, 2*j < N → coeff j w.d = coeff j v.d)

theorem mul_coeff_congr (n : ℕ) (p q r : PowerSeries F)
    (h : ∀ j, j ≤ n → coeff j q = coeff j r) :
    coeff n (p*q) = coeff n (p*r) := by
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

theorem mul_coeff_congr_strict (n : ℕ) (p q r : PowerSeries F)
    (hp : coeff 0 p = 0) (h : ∀ j, j < n → coeff j q = coeff j r) :
    coeff n (p*q) = coeff n (p*r) := by
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  by_cases hi : ij.1 = 0
  · simp [hi, hp]
  · rw [h ij.2 (by omega)]

end Frame

end Ustimenko
