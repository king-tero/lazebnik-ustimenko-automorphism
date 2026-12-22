import Fan.Together

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

def ModX (n : ℕ) (a b : PowerSeries F) : Prop := ∃ e, a = b + X^n*e

structure Low (n : ℕ) (w : Frame F) (d : F) : Prop where
  A : ModX (n-1) w.a 1
  D : ModX (n-1) w.d 1
  B : ModX n w.b 0
  Cc : ModX (n+1) w.c (C d*X^n)

structure High (n : ℕ) (w : Frame F) (d x : F) : Prop where
  A : ModX (n+1) w.a (1+C (x*d)*X^n)
  D : ModX (n+1) w.d (1+C (x*d)*X^n)
  B : ModX (n+1) w.b (C (x^2*d)*X^n)
  Cc : ModX (n+2) w.c 0

def lowStart (a b c : F) : Frame F :=
  bracket (bracket ((identityFrame F).lower b) ((identityFrame F).upper a))
    ((identityFrame F).lower c)

end Fan
