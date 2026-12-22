import Fan.Components
import Fan.Chain

noncomputable section
namespace Fan
open Ustimenko SimpleGraph

abbrev Auto (F : Type*) [Field F] (k : ℕ) := graph F k ≃g graph F k

variable {F : Type*} [Field F] {k : ℕ}

def Flip (f : Auto F k) : Prop := ∀ p, f (root F k p) = root F k (!p)

theorem Flip.inverse {f : Auto F k} (hf : Flip f) : Flip f.symm := by
  intro p
  rw [← RelIso.eq_symm_apply]
  simp [hf _]

def Local (f : Auto F k) : Prop :=
  ∀ {w x u y : Vertex F k}, (graph F k).Adj (root F k true) w →
    (graph F k).Adj w x → (graph F k).Adj (root F k true) u →
    (graph F k).Adj u y → label x = label y → label (f x) = label (f y)

def change (f : Auto F k) (p : Bool) (a : F) : F :=
  label (f (first p a))

inductive Generated : Frame F → Prop
  | start : Generated (identityFrame F)
  | next {w : Frame F} (h : Generated w) (p : Bool) (a : F) : Generated (w.step p a)

theorem Generated.balanced {w : Frame F} (h : Generated w) : w.balanced := by
  induction h with
  | start => exact identity_balanced
  | next _ p a ih => exact Frame.step_balanced ih p a

theorem Generated.word {w : Frame F} (h : Generated w) (p : Bool) (l : List F) :
    Generated (w.word p l) := by
  induction l generalizing w p with
  | nil => exact h
  | cons a l ih => exact ih (h.next p a) (!p)

def Global (f : Auto F k) : Prop :=
  ∀ {w : Frame F}, Generated w → ∀ p,
    label (f (w.endpt k (!p))) = change f p (label (w.endpt k (!p)))

end Fan
