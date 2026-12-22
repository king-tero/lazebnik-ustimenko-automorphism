import Fan.Flip

noncomputable section
namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] [CharP F 2]

private def turn : Vertex F 3 → Vertex F 3
  | .inl p => .inr ![p 0^2, p 2+p 0*p 1, p 1^2]
  | .inr l => .inl ![l 0, l 2, l 0*l 2+l 1^2]

private def square : Vertex F 3 → Vertex F 3
  | .inl p => .inl (fun i => p i^2)
  | .inr l => .inr (fun i => l i^2)

private theorem twice (v : Vertex F 3) : turn (turn v) = square v := by
  cases v with
  | inl p =>
    apply congrArg Sum.inl
    funext i; fin_cases i <;> simp [CharTwo.add_sq]
    ring_nf
    simp [CharTwo.two_eq_zero]
  | inr l =>
    apply congrArg Sum.inr
    funext i; fin_cases i <;> simp
    ring_nf
    simp [CharTwo.two_eq_zero]

omit [CharP F 2] in
private theorem incident_three (p l : Fin 3 → F) :
    Incident 3 (extend p) (extend l) ↔
      p 1+l 1=p 0*l 0 ∧ p 2+l 2=p 0*l 1 := by
  simp [Incident, extend]

private theorem cross_forward (p l : Fin 3 → F)
    (h : (graph F 3).Adj (.inl p) (.inr l)) :
    (graph F 3).Adj (turn (.inl p)) (turn (.inr l)) := by
  change Incident 3 (extend p) (extend l) at h
  change Incident 3 (extend ![l 0, l 2, l 0*l 2+l 1^2])
    (extend ![p 0^2, p 2+p 0*p 1, p 1^2])
  rw [incident_three] at h ⊢
  obtain ⟨h₁,h₂⟩ := h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  constructor
  · linear_combination (norm := skip) h₂ + p 0*h₁
    ring_nf
  · have hs := congrArg (fun z : F => z^2) h₁
    simp only [CharTwo.add_sq] at hs
    linear_combination (norm := skip) hs + l 0*h₂ + l 0*p 0*h₁
    ring_nf
    simp [CharTwo.two_eq_zero]

private theorem forward {v w : Vertex F 3} (h : (graph F 3).Adj v w) :
    (graph F 3).Adj (turn v) (turn w) := by
  cases v with
  | inl p =>
    cases w with
    | inl q => exact False.elim h
    | inr l => exact cross_forward p l h
  | inr l =>
    cases w with
    | inr q => exact False.elim h
    | inl p => exact (cross_forward p l h).symm

private theorem square_adj (v w : Vertex F 3) :
    (graph F 3).Adj (square v) (square w) ↔ (graph F 3).Adj v w := by
  cases v <;> cases w <;> simp only [square, graph]
  all_goals
    rw [incident_three, incident_three]
    simp only [← CharTwo.add_sq, ← mul_pow, CharTwo.sq_inj]

private theorem turn_injective : Function.Injective (turn : Vertex F 3 → Vertex F 3) := by
  intro v w h
  have hh := congrArg turn h
  rw [twice, twice] at hh
  cases v with
  | inl p =>
    cases w with
    | inr l => cases hh
    | inl q =>
      apply congrArg Sum.inl
      have hfun := Sum.inl.inj hh
      funext i
      exact CharTwo.sq_injective (congrFun hfun i)
  | inr l =>
    cases w with
    | inl p => cases hh
    | inr m =>
      apply congrArg Sum.inr
      have hfun := Sum.inr.inj hh
      funext i
      exact CharTwo.sq_injective (congrFun hfun i)

theorem quadrangle_flip (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    ∃ f : Auto F 3, Flip f := by
  let e : Vertex F 3 ≃ Vertex F 3 := Equiv.ofBijective turn
    (Finite.injective_iff_bijective.mp turn_injective)
  let f : Auto F 3 :=
    { e with
      map_rel_iff' := by
        intro v w
        constructor
        · intro h
          change (graph F 3).Adj (turn v) (turn w) at h
          have hh := forward h
          rw [twice, twice] at hh
          exact (square_adj v w).mp hh
        · exact forward }
  refine ⟨f, ?_⟩
  intro p
  cases p <;> simp [f, e, Equiv.ofBijective, turn, root, Frame.endpt,
    identityFrame, Frame.point, Frame.line, Frame.x, Frame.m, restrict] <;>
    funext i <;> fin_cases i <;> simp [restrict, Frame.point, Frame.line, Frame.x, Frame.m]

end Fan
