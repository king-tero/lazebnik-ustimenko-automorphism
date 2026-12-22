import Fan.Flip

noncomputable section
namespace Fan
open Ustimenko Ustimenko.Frame SimpleGraph
variable {F : Type*} [Field F] {k : ℕ}

private theorem first_image (hk : 1 ≤ k) {f : Auto F k} (hf : Flip f)
    (p : Bool) (a : F) : first (!p) (change f p a) = f (first p a) := by
  apply neighbors_unique hk identity_balanced (!p) (first_adj (!p) (change f p a))
  · have h := f.map_rel_iff.mpr (first_adj (k := k) p a)
    rw [hf p] at h
    exact h
  · exact first_label hk (!p) (change f p a)

theorem change_zero (hk : 1 ≤ k) {f : Auto F k} (hf : Flip f) (p : Bool) :
    change f p 0 = 0 := by
  have hz (u : Bool) : first (F := F) (k := k) u 0 = root F k (!u) := by
    cases u <;> simp [first, root, step, lower]
  unfold change
  rw [hz, hf, Bool.not_not]
  have he := hz (!p)
  simp only [Bool.not_not] at he
  rw [← he, first_label hk]

theorem change_symm (hk : 1 ≤ k) {f : Auto F k} (hf : Flip f) (p : Bool) (a : F) :
    change f.symm (!p) (change f p a) = a := by
  change label (f.symm (first (!p) (change f p a))) = a
  rw [first_image hk hf, f.symm_apply_apply, first_label hk]

theorem change_injective (hk : 1 ≤ k) {f : Auto F k} (hf : Flip f) (p : Bool) :
    Function.Injective (change f p) := by
  intro a b hab
  have hh := congrArg (change f.symm (!p)) hab
  simpa only [change_symm hk hf] using hh

theorem change_add_both (hk : 1 ≤ k) {f : Auto F k} (hf : Flip f)
    (h : ∀ (a b : F), change f true (a+b) = change f true a + change f true b)
    (g : ∀ (a b : F), change f.symm true (a+b) = change f.symm true a + change f.symm true b)
    (p : Bool) (a b : F) : change f p (a+b) = change f p a + change f p b := by
  cases p with
  | true => exact h a b
  | false =>
    apply change_injective hk hf.inverse true
    rw [g]
    simpa using (change_symm hk hf false (a+b)).trans
      (congrArg₂ (· + ·) (change_symm hk hf false a) (change_symm hk hf false b)).symm

end Fan
