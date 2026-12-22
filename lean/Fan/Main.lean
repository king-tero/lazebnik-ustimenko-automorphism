import Fan.Intrinsic
import Fan.Transitive
import Fan.Global
import Fan.Propagate
import Fan.Respect
import Fan.Contradiction
import Mathlib.FieldTheory.Finite.Basic

/-! Semisymmetry for every even field of order at least four and k ≡ 3 mod 4, k ≥ 7. -/

namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] {r : ℕ}

variable [Fintype F]

theorem no_flip [CharP F 2] (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r)
    (f : Auto F (4*r-5)) : ¬Flip f := by
  intro hf
  by_cases ho : r%2=1
  · have h := (point_fan hq hr).map f
    rw [hf true] at h
    exact no_line_fan hq hr ho h
  have he : r%2=0 := by omega
  have h4 : 4 ≤ r := by omega
  have hk : 1 ≤ 4*r-5 := by omega
  have all {g : Auto F (4*r-5)} (h : Flip g) : Global g :=
    propagate hk (local_everywhere hr (local_of_flip hq h4 he) h)
  have ha := change_add_both hk hf (change_add hq h4 he hf (all hf))
    (change_add hq h4 he hf.inverse (all hf.inverse))
  exact no_reversal hq h4 he (change_injective hk hf true) (change_injective hk hf false)
    (change_zero hk hf true) (change_zero hk hf false) (respects_change hr hf (all hf) ha)

theorem no_swap [CharP F 2] (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r)
    (f : Auto F (4*r-5)) (p l : Fin (4*r-5) → F) : f (Sum.inl p) ≠ Sum.inr l := by
  intro h
  obtain ⟨g,hg⟩ := flip_of_swap (by omega) f h
  exact no_flip hq hr g hg

theorem not_transitive [CharP F 2] (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r)
    (C : (graph F (4*r-5)).ConnectedComponent) : ¬vertexTransitive C.toSimpleGraph := by
  intro ht
  obtain ⟨g,hg⟩ := (component_iff_flip (by omega) C).mp ht
  exact no_flip hq hr g hg

theorem component_semisymmetric (he : Even (Fintype.card F)) (hq : 4 ≤ Fintype.card F)
    (hr : 3 ≤ r) (C : (graph F (4*r-5)).ConnectedComponent) :
    semisymmetric C.toSimpleGraph (Fintype.card F) := by
  have : CharP F 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr
    (Nat.even_iff.mp he))
  refine ⟨?_, edgeTransitive.component C (edges F (by omega)), not_transitive hq hr C⟩
  intro x
  rw [Nat.card_congr (neighbors C x), regular (by omega), Nat.card_eq_fintype_card]

theorem graph_semisymmetric (he : Even (Fintype.card F)) (hq : 4 ≤ Fintype.card F)
    (hr : 3 ≤ r) : semisymmetric (graph F (4*r-5)) (Fintype.card F) := by
  have : CharP F 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr
    (Nat.even_iff.mp he))
  refine ⟨fun v => (regular (by omega) v).trans Nat.card_eq_fintype_card, edges F (by omega), ?_⟩
  intro ht
  obtain ⟨f,hf⟩ := ht (.inl 0) (.inr 0)
  exact no_swap hq hr f 0 0 hf

end Fan
