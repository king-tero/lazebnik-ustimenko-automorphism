import Fan.Main
import Fan.Binary
import Fan.OddThree
import Fan.Quadrangle

/-! The exact transitivity criterion in even characteristic and for dimension three. -/

namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

theorem flip_three_iff (F : Type*) [Field F] [Fintype F] :
    (∃ f : Auto F 3, Flip f) ↔ Even (Fintype.card F) := by
  constructor
  · intro h
    exact Nat.not_odd_iff_even.mp (fun ho => odd_three ho h)
  · intro he
    have : CharP F 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr
      (Nat.even_iff.mp he))
    exact quadrangle_flip F

theorem even_flip_iff (he : Even (Fintype.card F)) (hk : 2 ≤ k) :
    (∃ f : Auto F k, Flip f) ↔ Fintype.card F = 2 ∨ k = 3 ∨ k%4 ≠ 3 := by
  constructor
  · rintro ⟨f,hf⟩
    by_contra! h
    have hq0 : 1 < Fintype.card F := Fintype.one_lt_card
    have hq : 4 ≤ Fintype.card F := by have := Nat.even_iff.mp he; omega
    have : CharP F 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr
      (Nat.even_iff.mp he))
    obtain ⟨r,hr,rfl⟩ : ∃ r, 3 ≤ r ∧ k = 4*r-5 := ⟨(k+5)/4,by omega,by omega⟩
    exact no_flip hq hr f hf
  · rintro (h|rfl|h)
    · exact binary_flip hk h
    · exact (flip_three_iff F).mpr he
    · exact symmetric_precision F hk h

theorem even_transitive_iff (he : Even (Fintype.card F)) (hk : 2 ≤ k) :
    vertexTransitive (graph F k) ↔ Fintype.card F = 2 ∨ k = 3 ∨ k%4 ≠ 3 :=
  (vertex_iff_flip hk).trans (even_flip_iff he hk)

theorem even_component_iff (he : Even (Fintype.card F)) (hk : 2 ≤ k)
    (C : (graph F k).ConnectedComponent) :
    vertexTransitive C.toSimpleGraph ↔ Fintype.card F = 2 ∨ k = 3 ∨ k%4 ≠ 3 :=
  (component_iff_flip hk C).trans (even_flip_iff he hk)

end Fan
