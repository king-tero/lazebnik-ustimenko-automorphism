import Fan.Model.Word
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Walks in the finite graph and alternating words on the two root groups. -/

noncomputable section
namespace Ustimenko
open PowerSeries SimpleGraph

abbrev Vertex (F : Type*) (k : ℕ) := Sum (Fin k → F) (Fin k → F)

def graph (F : Type*) [Field F] (k : ℕ) : SimpleGraph (Vertex F k) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => Incident k (extend p) (extend l)
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) <;> exact id⟩
  loopless := ⟨by rintro (a | a) <;> exact id⟩

variable {F : Type*} [Field F] {k : ℕ}

omit [Field F] in
theorem agree_of_restrict {a b : ℕ → F} (e : restrict k a = restrict k b) :
    Agree k a b := by
  intro i h h'
  have he := congrFun e ⟨i-1,by omega⟩
  simpa [restrict,Nat.sub_add_cancel h] using he

/-- Which side of the graph is current after n steps? -/
def side (u : Bool) (n : ℕ) : Bool := if n % 2 = 0 then u else !u

namespace Frame
variable {w : Frame F}

def endpt (w : Frame F) (k : ℕ) (u : Bool) : Vertex F k :=
  if u then .inl (restrict k w.point) else .inr (restrict k w.line)

theorem step_balanced (h : w.balanced) (u : Bool) (s : F) : (w.step u s).balanced := by
  cases u
  · exact w.lower_balanced h s
  · exact w.upper_balanced h s

theorem word_balanced (h : w.balanced) (u : Bool) (l : List F) :
    (w.word u l).balanced := by
  induction l generalizing w u with
  | nil => exact h
  | cons s l ih => exact ih (step_balanced h u s) _

theorem product_word (v w : Frame F) (u : Bool) (l : List F) :
    v.product (w.word u l) = (v.product w).word u l := by
  induction l generalizing w u with
  | nil => rfl
  | cons s l ih =>
    rw [word,word,ih]
    cases u <;> simp [step,product_upper,product_lower]

theorem word_valid (h : w.valid) (u : Bool) (l : List F) : (w.word u l).valid := by
  induction l generalizing w u with
  | nil => exact h
  | cons s l ih =>
    cases u
    · exact ih (w.lower_valid h s) _
    · exact ih (w.upper_valid h s) _

theorem word_det (w : Frame F) (u : Bool) (l : List F) : (w.word u l).det = w.det := by
  induction l generalizing w u with
  | nil => rfl
  | cons s l ih =>
    rw [word, ih]
    cases u <;> simp [step,upper,lower,det] <;> ring

end Frame
end Ustimenko
