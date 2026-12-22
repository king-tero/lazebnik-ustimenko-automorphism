import Fan.Bound
import Fan.Obstruct
import Fan.End
import Fan.Dual
import Fan.Chain
import Fan.Fold

/-! The two types have different fan behaviour when r is odd. -/

namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] [CharP F 2] [Fintype F] {r : ℕ}

theorem line_rigidity (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r) {E : Frame F}
    (hs : ∀ s : F, ∃ l, Good r l ∧ Seen r false (pin s l) E)
    (hm : ∀ m : F, ∃ s l, Good r l ∧ (beam s l).m = m ∧ Seen r false (pin s l) E) :
    Box r (expand (E.cut r)) ∧ (expand (E.cut r)).c = 0 ∧
      (expand (E.cut r)).a = (expand (E.cut r)).d := by
  obtain ⟨l,hl,he⟩ := hs 0
  have hb := (beam_box hr hl he).1
  refine ⟨hb, force_diagonal hq hr hb ?_ ?_⟩
  · intro s
    obtain ⟨v,hv,h⟩ := hs s
    obtain ⟨u,hu⟩ := (beam_box hr hv h).2
    exact ⟨_, u, _, hu⟩
  · intro m
    obtain ⟨s,v,hv,rfl,h⟩ := hm m
    obtain ⟨u,hu⟩ := (beam_box hr hv h).2
    exact ⟨s, u, _, hu⟩

theorem point_fan (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r) :
    HasFan (graph F (4*r-5)) (2*r-1) (root F (4*r-5) true) :=
  (routes_iff (by omega) (by omega) true).mpr
    ((words_iff hr true).mp (point_words hq (by omega)))

theorem no_line_fan (hq : 4 ≤ Fintype.card F) (hr : 3 ≤ r) (ho : r%2=1) :
    ¬HasFan (graph F (4*r-5)) (2*r-1) (root F (4*r-5) false) := by
  intro h
  obtain ⟨E,hs,hm⟩ := (words_iff hr false).mpr
    ((routes_iff (by omega) (by omega) false).mp h)
  obtain ⟨-,hc,ha⟩ := line_rigidity hq hr hs hm
  obtain ⟨l,hl,he⟩ := hs 0
  obtain ⟨u,hu⟩ := (beam_box hr hl he).2
  exact exclude_symmetric hr ho hl hu hc ha

end Fan
