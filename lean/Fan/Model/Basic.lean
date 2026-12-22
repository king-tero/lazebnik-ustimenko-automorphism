import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic

/-!
Power-series coordinates of a marked edge. The entries of a frame are in row order.
The variables in a jet record the coefficients of the four entries below the level.
-/

noncomputable section
namespace Ustimenko

open PowerSeries

@[ext] structure Frame (F : Type*) [Field F] where
  a : PowerSeries F
  b : PowerSeries F
  c : PowerSeries F
  d : PowerSeries F

abbrev Jet (F : Type*) (n : ℕ) := Fin n → F × F × F × F

variable {F : Type*} [Field F] {n : ℕ}

namespace Frame

def valid (w : Frame F) : Prop :=
  coeff 0 w.a = 1 ∧ coeff 0 w.c = 0 ∧ coeff 0 w.d = 1

def x (w : Frame F) : F := coeff 1 w.c
def m (w : Frame F) : F := coeff 0 w.b

def det (w : Frame F) : PowerSeries F := w.a * w.d - w.b * w.c

def cut (w : Frame F) (n : ℕ) : Jet F n :=
  fun i => (coeff i.val w.a, coeff i.val w.b, coeff i.val w.c, coeff i.val w.d)

def upper (w : Frame F) (s : F) : Frame F :=
  ⟨w.a, w.b + C s * w.a, w.c, w.d + C s * w.c⟩

def lower (w : Frame F) (s : F) : Frame F :=
  ⟨w.a + X * (C s * w.b), w.b, w.c + X * (C s * w.d), w.d⟩

theorem upper_valid (w : Frame F) (hw : w.valid) (s : F) : (w.upper s).valid := by
  obtain ⟨ha,hc,hd⟩ := hw
  simp only [coeff_zero_eq_constantCoeff] at ha hc hd
  simp [valid, upper, ha, hc, hd]

theorem lower_valid (w : Frame F) (hw : w.valid) (s : F) : (w.lower s).valid := by
  obtain ⟨ha,hc,hd⟩ := hw
  simp only [coeff_zero_eq_constantCoeff] at ha hc hd
  simp [valid, lower, ha, hc, hd]

theorem upper_m (w : Frame F) (hw : w.valid) (s : F) : (w.upper s).m = w.m + s := by
  have ha := hw.1
  simp only [coeff_zero_eq_constantCoeff] at ha
  simp [upper, m, ha]

@[simp] theorem lower_m (w : Frame F) (s : F) : (w.lower s).m = w.m := rfl

@[simp] theorem upper_x (w : Frame F) (s : F) : (w.upper s).x = w.x := rfl

theorem lower_x (w : Frame F) (hw : w.valid) (s : F) : (w.lower s).x = w.x + s := by
  simp [lower, x, hw.2.2]

@[simp] theorem upper_zero (w : Frame F) : w.upper 0 = w := by
  simp [upper]

@[simp] theorem upper_add (w : Frame F) (s r : F) :
    (w.upper s).upper r = w.upper (s+r) := by
  ext <;> simp [upper, add_mul, add_assoc]

end Frame

def expand (z : Jet F n) : Frame F :=
  ⟨mk (fun i => if hi : i < n then (z ⟨i, hi⟩).1 else 0),
   mk (fun i => if hi : i < n then (z ⟨i, hi⟩).2.1 else 0),
   mk (fun i => if hi : i < n then (z ⟨i, hi⟩).2.2.1 else 0),
   mk (fun i => if hi : i < n then (z ⟨i, hi⟩).2.2.2 else 0)⟩

def identityFrame (F : Type*) [Field F] : Frame F := ⟨1,0,0,1⟩

end Ustimenko
