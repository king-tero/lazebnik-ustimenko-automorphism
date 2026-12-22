import Fan.Rays
import Fan.Change

/-! An interchange would preserve equality of second labels.
The last labels then force additivity. -/

noncomputable section
namespace Fan
open Ustimenko SimpleGraph

variable {F : Type*} [Field F] [CharP F 2] [Fintype F] {r : ℕ}

private theorem image_rays (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r)
    {f : Auto F (4*r-5)} (hf : Flip f) {b d : F} {l : List F}
    (h : UniformTail r (b::l) d) {w x u y : Vertex F (4*r-5)}
    (hw : (graph F _).Adj (root F _ true) w) (hx : (graph F _).Adj w x)
    (hu : (graph F _).Adj (root F _ true) u) (hy : (graph F _).Adj u y)
    (hb : label x = b) (hc : label y = b) :
    label (f x) = label (f y) ∧
    label (f ((beam (label w) (b::l)).endpt (4*r-5) false)) + label (f w) =
    label (f ((beam (label u) (b::l)).endpt (4*r-5) false)) + label (f u) := by
  have ht := (h.through hr).map f
  have ha := (UniformTail.ray hr (hb.symm ▸ h) hw hx).map f
  have hg := (UniformTail.ray hr (hc.symm ▸ h) hu hy).map f
  rw [hf true, hb] at ha
  rw [hf true, hc] at hg
  rw [hf true] at ht
  exact line_concurrence hq hr ht ha hg

theorem local_of_flip (hq : 4 ≤ Fintype.card F) (hr : 4 ≤ r) (ho : r%2=0)
    (f : Auto F (4*r-5)) (hf : Flip f) : Local f := by
  intro w x u y hw hx hu hy he
  by_cases hz : label x = 0
  · have iz : label (root F (4*r-5) true) = 0 := by
      unfold root
      rw [label_endpt (by omega)]
      simp [identityFrame, Frame.x]
    have zero (p q : Vertex F (4*r-5)) (hp : (graph F _).Adj (root F _ true) p)
        (hq' : (graph F _).Adj p q) (hz' : label q = 0) : q = root F _ true := by
      obtain ⟨s,rfl⟩ := lift_adj identity_balanced true hp
      exact neighbors_unique (by omega) (Frame.step_balanced identity_balanced true s) false
        hq' hp.symm (hz'.trans iz.symm)
    rw [zero w x hw hx hz, zero u y hu hy (he.symm.trans hz)]
  obtain ⟨l,d,h⟩ := prescribed_head hq hr ho _ hz
  exact (image_rays hq (by omega) hf h hw hx hu hy rfl he.symm).1

private theorem shifted (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r)
    {f : Auto F (4*r-5)} (hf : Flip f) (hg : Global f)
    {b d : F} {l : List F} (h : UniformTail r (b::l) d) (s : F) :
    change f true (s+d) + change f true s = change f true d := by
  have hk : 1 ≤ 4*r-5 := by omega
  have next (a : F) : ∃ x, (graph F (4*r-5)).Adj (first true a) x ∧ label x = b :=
    neighbors_label hk (Frame.step_balanced identity_balanced true a) false b
  obtain ⟨x,hx,hb⟩ := next s
  obtain ⟨y,hy,hc⟩ := next 0
  have eq := (image_rays hq hr hf h (first_adj true s) hx (first_adj true 0) hy hb hc).2
  have lab (a : F) :
      label (f ((beam a (b::l)).endpt (4*r-5) false)) = change f true (a+d) := by
    have gg : Generated (beam a (b::l)) := Generated.start.word true (a::b::l)
    have g := hg gg true
    simpa only [label_endpt hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (h.2 a).2] using g
  rw [first_label hk, first_label hk, lab, lab, zero_add] at eq
  change change f true (s+d) + change f true s = change f true d + change f true 0 at eq
  rwa [change_zero hk hf, add_zero] at eq

theorem change_add (hq : 4 ≤ Fintype.card F) (hr : 4 ≤ r) (ho : r%2=0)
    {f : Auto F (4*r-5)} (hf : Flip f) (hg : Global f) (s d : F) :
    change f true (s+d) = change f true s + change f true d := by
  by_cases hz : d = 0
  · simp [hz, change_zero (by omega) hf]
  obtain ⟨l,h⟩ := prescribed_shift hq hr ho _ hz
  cases l with
  | nil =>
    have hl := h.1.1
    simp only [List.length_nil] at hl
    omega
  | cons b l =>
    have hh := shifted hq (by omega) hf hg h s
    rw [← hh, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

end Fan
