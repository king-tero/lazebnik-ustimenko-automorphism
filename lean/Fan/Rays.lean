import Fan.Flip
import Fan.Arm
import Fan.Line
import Fan.Scale
import Fan.Uniform

/-! For a fixed terminal vertex, line fans remember two labels. -/

noncomputable section
namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] {k r : ℕ}

def Through (r : ℕ) (v z : Vertex F k) : Prop :=
  (∀ w, (graph F k).Adj v w → ∃ y, Route (graph F k) v w (2*r-1) y z) ∧
    ∀ y, (graph F k).Adj y z → ∃ w, Route (graph F k) v w (2*r-1) y z

theorem Through.map {v z : Vertex F k} (f : Auto F k) (h : Through r v z) :
    Through r (f v) (f z) := by
  constructor
  · intro w hw
    obtain ⟨w,rfl⟩ := f.surjective w
    obtain ⟨y,hy⟩ := h.1 w (f.map_rel_iff.mp hw)
    exact ⟨f y,hy.map f⟩
  · intro y hy
    obtain ⟨y,rfl⟩ := f.surjective y
    obtain ⟨w,hw⟩ := h.2 y (f.map_rel_iff.mp hy)
    exact ⟨f w,hw.map f⟩

theorem Arm.map {v w x y z : Vertex F k} (f : Auto F k) (h : Arm r v w x y z) :
    Arm r (f v) (f w) (f x) (f y) (f z) :=
  ⟨f.map_rel_iff.mpr h.1, f.injective.ne h.2.1, h.2.2.map f⟩

variable {l : List F} {d : F}

theorem UniformTail.through (hr : 3 ≤ r) (h : UniformTail r l d) :
    Through r (root F (4*r-5) true) (finish (4*r-5) true 0 l) := by
  have hk : 1 ≤ 4*r-5 := by omega
  have he (s : F) := (finish_iff hr true s 0 l l).mpr (h.2 s).1
  constructor
  · intro w hw
    obtain ⟨s,rfl⟩ := lift_adj identity_balanced true hw
    exact ⟨_,(from_first (by omega) hk true s _ _).mpr ⟨l,h.1,rfl,he s⟩⟩
  · intro y hy
    let s := label y - d
    have he' := he s
    have hb := Frame.word_balanced identity_balanced true (s::l)
    have hy' : (graph F (4*r-5)).Adj (finish (4*r-5) true s l) y := he'.symm ▸ hy.symm
    have hm : lastLabel true s l = label y := by
      rw [lastLabel_beam, (h.2 s).2]; exact sub_add_cancel _ _
    have hey := neighbors_unique hk hb true (adj_flip hb true _) hy'
      ((last_label hk true s l).trans hm)
    exact ⟨_,(from_first (by omega) hk true s y _).mpr ⟨l,h.1,hey,he'⟩⟩

theorem UniformTail.ray (hr : 3 ≤ r) {w x : Vertex F (4*r-5)}
    (h : UniformTail r (label x::l) d)
    (hw : (graph F (4*r-5)).Adj (root F (4*r-5) true) w)
    (hx : (graph F (4*r-5)).Adj w x) :
    Arm r (root F (4*r-5) true) w x
      ((beam (label w) (label x::l)).endpt (4*r-5) false)
      (finish (4*r-5) true 0 (label x::l)) := by
  have he := (finish_iff hr true (label w) 0 _ _).mpr (h.2 (label w)).1
  apply (arm_iff (by omega) (by omega) true _ _ _ _).mpr
  refine ⟨l,h.1,(last_label (by omega) true _ _).symm,he,hw.symm,hx,?_⟩
  rw [← he]
  exact (adj_flip (Frame.word_balanced identity_balanced true _) true _).symm

theorem line_concurrence [CharP F 2] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (hr : 3 ≤ r) {w x y u a b z : Vertex F (4*r-5)}
    (ht : Through r (root F (4*r-5) false) z)
    (h : Arm r (root F (4*r-5) false) w x y z)
    (g : Arm r (root F (4*r-5) false) u a b z) :
    label x = label a ∧ label y + label w = label b + label u := by
  have hk : 1 ≤ 4*r-5 := by omega
  have h2 : 2 ≤ r := by omega
  obtain ⟨l,hl,hm,he,-⟩ := (arm_iff h2 hk false w x y z).mp h
  obtain ⟨j,hj,hn,hg,-⟩ := (arm_iff h2 hk false u a b z).mp g
  let E := pin (label w) (label x::l)
  have read {s : F} {t : List F} (hh : finish (4*r-5) false s t = z) :
      Seen r false (pin s t) E :=
    (finish_iff hr false _ _ _ _).mp (hh.trans he.symm)
  have hs (s : F) : ∃ t, Good r t ∧ Seen r false (pin s t) E := by
    obtain ⟨v,hv⟩ := ht.1 (first false s) (first_adj false s)
    obtain ⟨t,ht',-,hv'⟩ := (from_first h2 hk false s v z).mp hv
    exact ⟨t, ht', read hv'⟩
  have ht' (m : F) : ∃ s t, Good r t ∧ (beam s t).m = m ∧ Seen r false (pin s t) E := by
    obtain ⟨v,hv,hvm⟩ := neighbors_label hk
      (Frame.word_balanced identity_balanced false (label w::label x::l)) false m
    change (graph F (4*r-5)).Adj (finish _ false _ _) v at hv
    rw [he] at hv
    obtain ⟨t,htv⟩ := ht.2 v hv.symm
    obtain ⟨s,hs'⟩ := lift_adj identity_balanced false (route_adj htv)
    change first false s = t at hs'
    rw [← hs'] at htv
    obtain ⟨q,hq',hy,hz⟩ := (from_first h2 hk false s v z).mp htv
    refine ⟨s,q,hq',?_,read hz⟩
    rw [← lastLabel_beam false, ← last_label hk, hy, hvm]
  obtain ⟨hb,hc,ha⟩ := line_rigidity hq hr hs ht'
  obtain ⟨u',hu⟩ := (beam_box hr hl (read he)).2
  obtain ⟨v',hv⟩ := (beam_box hr hj (read hg)).2
  rw [← hm, ← hn, lastLabel_beam, lastLabel_beam]
  exact same_parameters hr hb hc ha hl hj hu hv

end Fan
