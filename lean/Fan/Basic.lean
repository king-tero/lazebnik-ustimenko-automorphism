import Fan.Model.Walk
import Fan.Model.Short
import Mathlib.RingTheory.PowerSeries.Inverse

/-! A fan of reduced walks. Matrices use t rather than its square root. -/

noncomputable section
namespace Fan
open Ustimenko PowerSeries SimpleGraph

inductive Route {V : Type*} (G : SimpleGraph V) : V → V → ℕ → V → V → Prop
  | stop {v w : V} (h : G.Adj v w) : Route G v w 0 v w
  | more {v w x y z : V} {n : ℕ} (h : G.Adj v w) (hne : v ≠ x)
      (tail : Route G w x n y z) : Route G v w (n+1) y z

def HasFan {V : Type*} (G : SimpleGraph V) (n : ℕ) (v : V) : Prop :=
  ∃ z, (∀ w, G.Adj v w → ∃ y, Route G v w n y z) ∧
    ∀ y, G.Adj y z → ∃ w, Route G v w n y z

variable {F : Type*} [Field F]

def Good (r : ℕ) (l : List F) : Prop :=
  l.length = 2*r-1 ∧ ∀ a ∈ l, a ≠ 0

def beam (s : F) (l : List F) : Frame F :=
  (identityFrame F).word true (s::l)

def pin (s : F) (l : List F) : Frame F :=
  (beam s l).upper (-(beam s l).m)

def root (F : Type*) [Field F] (k : ℕ) (p : Bool) : Vertex F k :=
  (identityFrame F).endpt k p

def finish (k : ℕ) (p : Bool) (s : F) (l : List F) : Vertex F k :=
  ((identityFrame F).word p (s::l)).endpt k p

def lastLabel (p : Bool) (s : F) (l : List F) : F :=
  let w := (identityFrame F).word p (s::l)
  if p then w.m else w.x

def Seen (r : ℕ) (p : Bool) (g h : Frame F) : Prop :=
  (∀ j < r, coeff j g.a = coeff j h.a) ∧
  (∀ j < (if p then r-1 else r), coeff j g.b = coeff j h.b) ∧
  (∀ j < (if p then r+1 else r), coeff j g.c = coeff j h.c) ∧
  (∀ j < r, coeff j g.d = coeff j h.d)

def AllLabels (F : Type*) [Field F] (r k : ℕ) (p : Bool) : Prop :=
  ∃ z : Vertex F k,
    (∀ s : F, ∃ l, Good r l ∧ finish k p s l = z) ∧
    ∀ m : F, ∃ s l, Good r l ∧ lastLabel p s l = m ∧ finish k p s l = z

def AllWords (F : Type*) [Field F] (r : ℕ) (p : Bool) : Prop :=
  ∃ E : Frame F,
    (∀ s : F, ∃ l, Good r l ∧ Seen r p (pin s l) E) ∧
    ∀ m : F, ∃ s l, Good r l ∧ (beam s l).m = m ∧ Seen r p (pin s l) E

def Below (r : ℕ) (f : PowerSeries F) : Prop := ∀ j, r ≤ j → coeff j f = 0

structure Box (r : ℕ) (E : Frame F) : Prop where
  valid : E.valid
  A : Below r E.a
  B : Below r E.b
  Cc : Below r E.c
  D : Below r E.d

structure Acts (r : ℕ) (E W : Frame F) (s m u : F) : Prop where
  u_ne : u ≠ 0
  det : W.det = 1
  A : W.a = E.a + C (s*u) * X^r
  B : W.b = E.b + C m * E.a
  Cc : W.c = E.c + C u * X^r
  D : W.d = E.d + C m * E.c
  lead : coeff (r-1) W.d ≠ 0
  link : coeff (r-1) W.b = s * coeff (r-1) W.d
  next : coeff (r-1) W.c = 0 → coeff (r-2) W.d ≠ 0

end Fan
