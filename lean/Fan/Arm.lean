import Fan.Chain

noncomputable section
namespace Fan
open Ustimenko Ustimenko.Frame SimpleGraph
variable {F : Type*} [Field F] {k r : ℕ}

def Arm (r : ℕ) (v w x y z : Vertex F k) : Prop :=
  (graph F k).Adj v w ∧ v ≠ x ∧ Route (graph F k) w x (2*r-2) y z

private def secondFrame (p : Bool) (s t : F) : Frame F :=
  ((identityFrame F).step p s).step (!p) t

private theorem second_balanced (p : Bool) (s t : F) :
    (secondFrame p s t).balanced :=
  step_balanced (step_balanced identity_balanced p s) (!p) t

private theorem second_label (hk : 1 ≤ k) (p : Bool) (s t : F) :
    label ((secondFrame p s t).endpt k p) = t := by
  rw [label_endpt hk]
  cases p <;> simp [secondFrame, step, identityFrame, Frame.x, Frame.m, lower, upper]

private theorem second_first (p : Bool) (s t : F) :
    (secondFrame p s t).endpt k (!p) = first p s :=
  step_fixes (step_balanced identity_balanced p s) (!p) t k

private theorem first_eq (hk : 1 ≤ k) (p : Bool) {w : Vertex F k}
    (h : (graph F k).Adj (root F k p) w) : first p (label w) = w := by
  obtain ⟨s, hs⟩ := lift_adj identity_balanced p h
  change first p s = w at hs
  have he := congrArg label hs
  rw [first_label hk] at he
  rw [← he]
  exact hs

private theorem second_eq (hk : 1 ≤ k) (p : Bool) {w x : Vertex F k}
    (hw : (graph F k).Adj (root F k p) w) (hx : (graph F k).Adj w x) :
    (secondFrame p (label w) (label x)).endpt k p = x := by
  have hfirst := first_eq hk p hw
  apply neighbors_unique hk (step_balanced identity_balanced p (label w)) (!p)
  · have h := adj_step (step_balanced identity_balanced p (label w)) (!p) (label x) k
    simpa [Bool.not_not, secondFrame] using h
  · change (graph F k).Adj (first p (label w)) x
    rw [hfirst]
    exact hx
  · exact second_label hk p _ _

private theorem route_last {v w y z : Vertex F k} {n : ℕ}
    (h : Route (graph F k) v w n y z) : (graph F k).Adj y z := by
  induction h with
  | stop h => exact h
  | more _ _ _ ih => exact ih

private theorem arm_frame (hr : 2 ≤ r) (hk : 1 ≤ k) (p : Bool) (s t : F)
    (y z : Vertex F k) :
    Arm r (root F k p) (first p s) ((secondFrame p s t).endpt k p) y z ↔
    t ≠ 0 ∧ ∃ l, l.length = 2*r-2 ∧ (∀ a ∈ l, a ≠ 0) ∧
      (((identityFrame F).word p (s::t::l)).endpt k (!p)) = y ∧
      finish k p s (t::l) = z := by
  have hs : side p (2*r-2) = p := by
    have he : (2*r-2) % 2 = 0 := by omega
    simp [side, he]
  have hne := step_ne hk (step_balanced identity_balanced p s) (!p) t
  simp only [Bool.not_not, step_fixes identity_balanced] at hne
  change root F k p ≠ (secondFrame p s t).endpt k p ↔ t ≠ 0 at hne
  have he := route_words hk (second_balanced p s t) p (n := 2*r-2) (y := y) (z := z)
  rw [second_first] at he
  simp only [hs] at he
  have hword (l : List F) : (secondFrame p s t).word p l =
      (identityFrame F).word p (s::t::l) := by simp [Frame.word, secondFrame]
  simp only [hword] at he
  change Arm r (root F k p) (first p s) ((secondFrame p s t).endpt k p) y z ↔ _
  unfold Arm
  rw [hne, he]
  simp only [first_adj, true_and, finish]

theorem arm_iff (hr : 2 ≤ r) (hk : 1 ≤ k) (p : Bool) (w x y z : Vertex F k) :
    Arm r (root F k p) w x y z ↔
    ∃ l, Good r (label x::l) ∧ lastLabel p (label w) (label x::l) = label y ∧
      finish k p (label w) (label x::l) = z ∧ (graph F k).Adj w (root F k p) ∧
      (graph F k).Adj w x ∧ (graph F k).Adj y z := by
  constructor
  · intro h
    have hw := h.1
    have hx := route_adj h.2.2
    have hy := route_last h.2.2
    have hf := first_eq hk p hw
    have hs := second_eq hk p hw hx
    have hh := h
    rw [← hf, ← hs] at hh
    obtain ⟨ht, l, hl, hn, hey, hz⟩ := (arm_frame hr hk p (label w) (label x) y z).mp hh
    refine ⟨l, ⟨by simp only [List.length_cons]; omega, ?_⟩, ?_, hz, hw.symm, hx, hy⟩
    · simpa using And.intro ht hn
    · rw [← last_label hk, hey]
  · rintro ⟨l, hl, hm, hz, hw, hx, hy⟩
    have hf := first_eq hk p hw.symm
    have hs := second_eq hk p hw.symm hx
    have hb := word_balanced identity_balanced p (label w::label x::l)
    have hfin : (((identityFrame F).word p (label w::label x::l)).endpt k p) = z := hz
    have hy' : (graph F k).Adj (((identityFrame F).word p (label w::label x::l)).endpt k p) y := by
      rw [hfin]
      exact hy.symm
    have hey := neighbors_unique hk hb p (adj_flip hb p k) hy'
      ((last_label hk p (label w) (label x::l)).trans hm)
    rw [← hf, ← hs]
    apply (arm_frame hr hk p (label w) (label x) y z).mpr
    refine ⟨hl.2 _ (List.mem_cons_self), l, ?_, ?_, hey, hz⟩
    · have hlen := hl.1
      simp only [List.length_cons] at hlen
      omega
    · exact fun a ha => hl.2 a (List.mem_cons_of_mem _ ha)

end Fan
