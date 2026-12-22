import Fan.Flip

/-! Propagation of a local equality along an arbitrary word. -/

namespace Fan
open Ustimenko SimpleGraph

variable {F : Type*} [Field F] {k : ℕ}

theorem propagate (hk : 1 ≤ k) {f : Auto F k}
    (loc : ∀ {w : Frame F}, Generated w → ∀ p {a x b y : Vertex F k},
      (graph F k).Adj (w.endpt k p) a → (graph F k).Adj a x →
      (graph F k).Adj (w.endpt k p) b → (graph F k).Adj b y →
      label x = label y → label (f x) = label (f y)) : Global f := by
  have nbr {w : Frame F} (h : Generated w) :
      ∀ p (x : Vertex F k), (graph F k).Adj (w.endpt k p) x →
        label (f x) = change f p (label x) := by
    induction h with
    | start =>
      intro p x hx
      obtain ⟨a,rfl⟩ := lift_adj identity_balanced p hx
      change label (f (first p a)) = change f p (label (first p a))
      rw [first_label hk]
      rfl
    | @next w hg p a ih =>
      intro q x hx
      by_cases hq : q = p
      · subst q
        rw [step_fixes hg.balanced] at hx
        exact ih p x hx
      have hq' : q = !p := by cases p <;> cases q <;> first | rfl | exact False.elim (hq rfl)
      subst q
      obtain ⟨y,hy,he⟩ := neighbors_label hk hg.balanced (!p) (label x)
      rw [loc hg p (adj_step hg.balanced p a _) hx (adj_flip hg.balanced p _) hy he.symm,
        ih _ y hy,he]
  intro w h p
  exact nbr h p _ (adj_flip h.balanced p _)

end Fan
