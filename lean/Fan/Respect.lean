import Fan.Flip
import Fan.Together
import Fan.Mirror
import Fan.Flag

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

private theorem step_label {k : ℕ} (hk : 1 ≤ k) {w : Frame F}
    (hw : w.balanced) (p : Bool) (s : F) :
    label ((w.step p s).endpt k (!p)) = label (w.endpt k (!p)) + s := by
  rw [label_endpt hk, label_endpt hk]
  cases p <;> simp [Frame.step, Frame.lower_x w hw.1, Frame.upper_m w hw.1]

private theorem map_step {k : ℕ} (hk : 1 ≤ k) {f : Auto F k} (hg : Global f)
    (ha : ∀ (p : Bool) (a b : F), change f p (a+b) = change f p a + change f p b)
    {w v : Frame F} (hw : Generated w) (hv : v.balanced)
    (he : ∀ p, f (w.endpt k p) = v.endpt k (!p)) (p : Bool) (s : F) :
    ∀ q, f ((w.step p s).endpt k q) =
      (v.step (!p) (change f p s)).endpt k (!q) := by
  have hs : f ((w.step p s).endpt k (!p)) =
      (v.step (!p) (change f p s)).endpt k p := by
    apply neighbors_unique hk hv (!p)
    · rw [← he p]
      exact f.map_rel_iff.mpr (adj_step hw.balanced p s k)
    · simpa using adj_step hv (!p) (change f p s) k
    · have hnew := hg (hw.next p s) p
      have hold := hg hw p
      have hl := congrArg label (he (!p))
      simp only [Bool.not_not] at hl
      rw [hnew, step_label hk hw.balanced p s, ha, ← hold, hl]
      exact (by simpa using (step_label hk hv (!p) (change f p s)).symm)
  intro q
  cases p <;> cases q
  · simpa only [Bool.not_false, Bool.not_true, step_fixes hw.balanced,
      step_fixes hv] using he false
  · simpa using hs
  · simpa using hs
  · simpa only [Bool.not_false, Bool.not_true, step_fixes hw.balanced,
      step_fixes hv] using he true

private theorem paired_action {r : ℕ} (hr : 3 ≤ r) {f : Auto F (4*r-5)}
    (hf : Flip f) (hg : Global f)
    (ha : ∀ (p : Bool) (a b : F), change f p (a+b) = change f p a + change f p b)
    {w v : Frame F} (h : Together (change f true) (change f false) w v) :
    Generated w ∧ ∃ a : Frame F, a.balanced ∧ Mirror v a ∧
      ∀ p, f (w.endpt (4*r-5) p) = a.endpt (4*r-5) (!p) := by
  induction h with
  | start =>
    exact ⟨Generated.start, identityFrame F, identity_balanced,
      by simp [Mirror, identityFrame], hf⟩
  | @upper w v h x ih =>
    obtain ⟨hw,a,hb,hm,he⟩ := ih
    exact ⟨hw.next true x, a.step false (change f true x),
      Frame.step_balanced hb _ _, mirror_step hm true _,
      map_step (by omega) hg ha hw hb he true x⟩
  | @lower w v h x ih =>
    obtain ⟨hw,a,hb,hm,he⟩ := ih
    exact ⟨hw.next false x, a.step true (change f false x),
      Frame.step_balanced hb _ _, mirror_step hm false _,
      map_step (by omega) hg ha hw hb he false x⟩

theorem respects_change {r : ℕ} (hr : 3 ≤ r) {f : Auto F (4*r-5)}
    (hf : Flip f) (hg : Global f)
    (ha : ∀ (p : Bool) (a b : F), change f p (a+b) = change f p a + change f p b) :
    Respects r (change f true) (change f false) := by
  intro u v w z h g he
  obtain ⟨hu,a,hb,hm,hp⟩ := paired_action hr hf hg ha h
  obtain ⟨hw,b,hc,hn,hq⟩ := paired_action hr hf hg ha g
  apply (mirror_seen hm hn).mp
  apply (flag_seen hr hb hc).mp
  intro p
  have hh := (flag_seen hr hu.balanced hw.balanced).mpr he (!p)
  have hh' := congrArg f hh
  simpa only [hp, hq, Bool.not_not] using hh'

end Fan
