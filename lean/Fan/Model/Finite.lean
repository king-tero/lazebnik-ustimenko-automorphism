import Fan.Model.Graph

noncomputable section
namespace Ustimenko
variable {F : Type*} [Field F]
open Classical

def extend {k : ℕ} (p : Fin k → F) (i : ℕ) : F :=
  if h : 1 ≤ i ∧ i ≤ k then p ⟨i-1, by omega⟩ else 0

def restrict (k : ℕ) (p : ℕ → F) : Fin k → F := fun i => p (i.val+1)

@[simp] theorem restrict_extend {k : ℕ} (p : Fin k → F) : restrict k (extend p) = p := by
  funext i
  simp [restrict, extend, i.isLt]

theorem extend_restrict {k : ℕ} (p : ℕ → F) : Agree k (extend (restrict k p)) p := by
  intro i hi hik
  simp [extend, restrict, hi, hik, Nat.sub_add_cancel hi]

def neighborLine (p : ℕ → F) (m : F) (i : ℕ) : F :=
  if i ≤ 1 then m else
  if i = 2 then p 1 * m - p i else
  if i = 3 then p 1 * neighborLine p m 2 - p i else
  if i % 4 < 2 then p (i-2) * m - p i
  else p 1 * neighborLine p m (i-2) - p i
termination_by i

def neighborPoint (l : ℕ → F) (x : F) (i : ℕ) : F :=
  if i ≤ 1 then x else
  if i = 2 then x * l 1 - l i else
  if i = 3 then x * l 2 - l i else
  if i % 4 < 2 then neighborPoint l x (i-2) * l 1 - l i
  else x * l (i-2) - l i
termination_by i

@[simp] theorem neighborLine_one (p : ℕ → F) (m : F) : neighborLine p m 1 = m := by
  rw [neighborLine]; simp
@[simp] theorem neighborPoint_one (l : ℕ → F) (x : F) : neighborPoint l x 1 = x := by
  rw [neighborPoint]; simp

theorem neighborLine_incident (k : ℕ) (p : ℕ → F) (m : F) :
    Incident k p (neighborLine p m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rw [neighborLine]; simp
  · intro _; conv_lhs => rhs; rw [neighborLine]
    simp
  all_goals
    intro j _
    rw [neighborLine]
    simp [show ¬4*j+4 ≤ 1 by omega, show ¬4*j+5 ≤ 1 by omega,
      show ¬4*j+6 ≤ 1 by omega, show ¬4*j+7 ≤ 1 by omega]

theorem neighborPoint_incident (k : ℕ) (l : ℕ → F) (x : F) :
    Incident k (neighborPoint l x) l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rw [neighborPoint]; simp
  · intro _; rw [neighborPoint]; simp
  all_goals
    intro j _
    rw [neighborPoint]
    simp [show ¬4*j+4 ≤ 1 by omega, show ¬4*j+5 ≤ 1 by omega,
      show ¬4*j+6 ≤ 1 by omega, show ¬4*j+7 ≤ 1 by omega]

theorem incident_line_unique {k : ℕ} {p l l' : ℕ → F}
    (h : Incident k p l) (h' : Incident k p l') (h1 : l 1 = l' 1) : Agree k l l' := by
  intro i hi hik
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 1
    · simpa [e] using h1
    by_cases e : i = 2
    · subst i; have := h.1 hik; have := h'.1 hik; linear_combination ‹p 2 + l 2 = p 1 * l 1› - ‹p 2 + l' 2 = p 1 * l' 1› + p 1 * h1
    by_cases e : i = 3
    · subst i
      have h2 := ih 2 (by omega) (by omega) (by omega)
      have a := h.2.1 hik
      have b := h'.2.1 hik
      linear_combination a - b + p 1 * h2
    have cases : ∃ j, i = 4*j+4 ∨ i = 4*j+5 ∨ i = 4*j+6 ∨ i = 4*j+7 := by
      refine ⟨(i-4)/4, ?_⟩; omega
    obtain ⟨j, e | e | e | e⟩ := cases
    · subst i
      have a := h.2.2.1 j hik
      have b := h'.2.2.1 j hik
      linear_combination a - b + p (4*j+2) * h1
    · subst i
      have a := h.2.2.2.1 j hik
      have b := h'.2.2.2.1 j hik
      linear_combination a - b + p (4*j+3) * h1
    · subst i
      have h2 := ih (4*j+4) (by omega) (by omega) (by omega)
      have a := h.2.2.2.2.1 j hik
      have b := h'.2.2.2.2.1 j hik
      linear_combination a - b + p 1 * h2
    · subst i
      have h2 := ih (4*j+5) (by omega) (by omega) (by omega)
      have a := h.2.2.2.2.2 j hik
      have b := h'.2.2.2.2.2 j hik
      linear_combination a - b + p 1 * h2

theorem incident_point_unique {k : ℕ} {l p p' : ℕ → F}
    (h : Incident k p l) (h' : Incident k p' l) (h1 : p 1 = p' 1) : Agree k p p' := by
  intro i hi hik
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 1
    · simpa [e] using h1
    by_cases e : i = 2
    · subst i; have a := h.1 hik; have b := h'.1 hik; linear_combination a - b + l 1 * h1
    by_cases e : i = 3
    · subst i
      have a := h.2.1 hik
      have b := h'.2.1 hik
      linear_combination a - b + l 2 * h1
    have cases : ∃ j, i = 4*j+4 ∨ i = 4*j+5 ∨ i = 4*j+6 ∨ i = 4*j+7 := by
      refine ⟨(i-4)/4, ?_⟩; omega
    obtain ⟨j, e | e | e | e⟩ := cases
    · subst i
      have h2 := ih (4*j+2) (by omega) (by omega) (by omega)
      have a := h.2.2.1 j hik
      have b := h'.2.2.1 j hik
      linear_combination a - b + l 1 * h2
    · subst i
      have h2 := ih (4*j+3) (by omega) (by omega) (by omega)
      have a := h.2.2.2.1 j hik
      have b := h'.2.2.2.1 j hik
      linear_combination a - b + l 1 * h2
    · subst i
      have a := h.2.2.2.2.1 j hik
      have b := h'.2.2.2.2.1 j hik
      linear_combination a - b + l (4*j+4) * h1
    · subst i
      have a := h.2.2.2.2.2 j hik
      have b := h'.2.2.2.2.2 j hik
      linear_combination a - b + l (4*j+5) * h1

theorem incident_congr {k : ℕ} {p p' l l' : ℕ → F}
    (hp : Agree k p p') (hl : Agree k l l') :
    Incident k p l ↔ Incident k p' l' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hk
      rw [← hp (2) (by omega) (by omega), ← hl (2) (by omega) (by omega), ← hp (1) (by omega) (by omega), ← hl (1) (by omega) (by omega)]
      exact h.1 hk
    · intro hk
      rw [← hp (3) (by omega) (by omega), ← hl (3) (by omega) (by omega), ← hp (1) (by omega) (by omega), ← hl (2) (by omega) (by omega)]
      exact h.2.1 hk
    · intro j hk
      rw [← hp (4*j+4) (by omega) (by omega), ← hl (4*j+4) (by omega) (by omega), ← hp (4*j+2) (by omega) (by omega), ← hl (1) (by omega) (by omega)]
      exact h.2.2.1 j hk
    · intro j hk
      rw [← hp (4*j+5) (by omega) (by omega), ← hl (4*j+5) (by omega) (by omega), ← hp (4*j+3) (by omega) (by omega), ← hl (1) (by omega) (by omega)]
      exact h.2.2.2.1 j hk
    · intro j hk
      rw [← hp (4*j+6) (by omega) (by omega), ← hl (4*j+6) (by omega) (by omega), ← hp (1) (by omega) (by omega), ← hl (4*j+4) (by omega) (by omega)]
      exact h.2.2.2.2.1 j hk
    · intro j hk
      rw [← hp (4*j+7) (by omega) (by omega), ← hl (4*j+7) (by omega) (by omega), ← hp (1) (by omega) (by omega), ← hl (4*j+5) (by omega) (by omega)]
      exact h.2.2.2.2.2 j hk
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hk
      rw [hp (2) (by omega) (by omega), hl (2) (by omega) (by omega), hp (1) (by omega) (by omega), hl (1) (by omega) (by omega)]
      exact h.1 hk
    · intro hk
      rw [hp (3) (by omega) (by omega), hl (3) (by omega) (by omega), hp (1) (by omega) (by omega), hl (2) (by omega) (by omega)]
      exact h.2.1 hk
    · intro j hk
      rw [hp (4*j+4) (by omega) (by omega), hl (4*j+4) (by omega) (by omega), hp (4*j+2) (by omega) (by omega), hl (1) (by omega) (by omega)]
      exact h.2.2.1 j hk
    · intro j hk
      rw [hp (4*j+5) (by omega) (by omega), hl (4*j+5) (by omega) (by omega), hp (4*j+3) (by omega) (by omega), hl (1) (by omega) (by omega)]
      exact h.2.2.2.1 j hk
    · intro j hk
      rw [hp (4*j+6) (by omega) (by omega), hl (4*j+6) (by omega) (by omega), hp (1) (by omega) (by omega), hl (4*j+4) (by omega) (by omega)]
      exact h.2.2.2.2.1 j hk
    · intro j hk
      rw [hp (4*j+7) (by omega) (by omega), hl (4*j+7) (by omega) (by omega), hp (1) (by omega) (by omega), hl (4*j+5) (by omega) (by omega)]
      exact h.2.2.2.2.2 j hk

omit [Field F] in
theorem restrict_congr {k : ℕ} {p p' : ℕ → F} (h : Agree k p p') :
    restrict k p = restrict k p' := by
  funext i
  exact h (i.val+1) (by omega) (by omega)

end Ustimenko
