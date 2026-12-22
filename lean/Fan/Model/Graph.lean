import Fan.Model.Basic

/-!
Both vertex classes have coordinates numbered 1 through k. We use infinite tuples
as representatives and require that the functions depend only on this interval.
-/

noncomputable section
namespace Ustimenko

variable {F : Type*} [Field F]

def Agree (k : ℕ) (p p' : ℕ → F) : Prop :=
  ∀ i, 1 ≤ i → i ≤ k → p i = p' i

def Incident (k : ℕ) (p l : ℕ → F) : Prop :=
  (2 ≤ k → p 2 + l 2 = p 1 * l 1) ∧
  (3 ≤ k → p 3 + l 3 = p 1 * l 2) ∧
  (∀ j, 4*j+4 ≤ k → p (4*j+4) + l (4*j+4) = p (4*j+2) * l 1) ∧
  (∀ j, 4*j+5 ≤ k → p (4*j+5) + l (4*j+5) = p (4*j+3) * l 1) ∧
  (∀ j, 4*j+6 ≤ k → p (4*j+6) + l (4*j+6) = p 1 * l (4*j+4)) ∧
  (∀ j, 4*j+7 ≤ k → p (4*j+7) + l (4*j+7) = p 1 * l (4*j+5))

end Ustimenko
