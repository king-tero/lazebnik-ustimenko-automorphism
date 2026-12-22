import Fan.Flag
import Fan.Descend
import Fan.Complete

/-! Vertex transitivity is equivalent to reversing the initial edge. -/

namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] {k : ℕ}

private theorem move_edge (hk : 2 ≤ k) (x y : Vertex F k) (h : (graph F _).Adj x y) :
    ∃ f : Auto F k,
      (f (root F _ true) = x ∧ f (root F _ false) = y) ∨
      (f (root F _ true) = y ∧ f (root F _ false) = x) := by
  rcases x with p | l <;> rcases y with p' | l'
  · exact False.elim h
  · obtain ⟨f,hf⟩ := move_flag_all hk p l' h
    exact ⟨f, Or.inl hf⟩
  · obtain ⟨f,hf⟩ := move_flag_all hk p' l h
    exact ⟨f, Or.inr hf⟩
  · exact False.elim h

theorem edges (F : Type*) [Field F] (hk : 2 ≤ k) : edgeTransitive (graph F k) := by
  intro x y u v hxy huv
  obtain ⟨e,he⟩ := move_edge hk x y hxy
  obtain ⟨f,hf⟩ := move_edge hk u v huv
  refine ⟨e.symm.trans f, ?_⟩
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [RelIso.trans_apply, RelIso.symm_apply_apply] <;> tauto

theorem flip_of_swap (hk : 2 ≤ k) (f : Auto F k) {p l : Fin k → F}
    (h : f (Sum.inl p) = Sum.inr l) : ∃ g : Auto F k, Flip g := by
  let w := restrict k (neighborLine (extend p) 0)
  have hw : (graph F _).Adj (.inl p) (.inr w) := adj_point p 0
  have hv := f.map_rel_iff.mpr hw
  rw [h] at hv
  cases he : f (.inr w) with
  | inr _ => rw [he] at hv; exact False.elim hv
  | inl v =>
    rw [he] at hv
    obtain ⟨a,ap,aw⟩ := move_flag_all hk p w hw
    obtain ⟨b,bv,bl⟩ := move_flag_all hk v l hv.symm
    refine ⟨(a.trans f).trans b.symm, ?_⟩
    intro u
    cases u
    · simp only [RelIso.trans_apply, aw, he, Bool.not_false]
      exact bv ▸ b.symm_apply_apply (root F _ true)
    · simp only [RelIso.trans_apply, ap, h, Bool.not_true]
      exact bl ▸ b.symm_apply_apply (root F _ false)

theorem vertex_iff_flip (hk : 2 ≤ k) :
    vertexTransitive (graph F k) ↔ ∃ f : Auto F k, Flip f := by
  constructor
  · intro ht
    obtain ⟨f,hf⟩ := ht (.inl 0) (.inr 0)
    exact flip_of_swap hk f hf
  · rintro ⟨f,hf⟩
    have orbit (x : Vertex F k) : ∃ g : Auto F k, g (root F k true) = x := by
      cases x with
      | inl p =>
        obtain ⟨g,hg,-⟩ := move_flag_all hk _ _ (adj_point p 0)
        exact ⟨g,hg⟩
      | inr l =>
        obtain ⟨g,-,hg⟩ := move_flag_all hk _ _ (adj_line l 0)
        exact ⟨f.trans g,by simp only [RelIso.trans_apply, hf true, Bool.not_true, hg]⟩
    intro x y
    obtain ⟨g,rfl⟩ := orbit x
    obtain ⟨h,rfl⟩ := orbit y
    exact ⟨g.symm.trans h,by simp⟩

theorem component_iff_flip (hk : 2 ≤ k) (C : (graph F k).ConnectedComponent) :
    vertexTransitive C.toSimpleGraph ↔ ∃ f : Auto F k, Flip f := by
  constructor
  · intro ht
    obtain ⟨p,l,hp,hl⟩ :
        ∃ p l : Fin k → F, Sum.inl p ∈ C.supp ∧ Sum.inr l ∈ C.supp := by
      obtain ⟨p|l,h⟩ := C.nonempty_supp
      · exact ⟨p,_,h,C.mem_supp_of_adj_mem_supp h (adj_point p 0)⟩
      · exact ⟨_,l,C.mem_supp_of_adj_mem_supp h (adj_line l 0).symm,h⟩
    obtain ⟨f,hf⟩ := ht ⟨Sum.inl p,hp⟩ ⟨Sum.inr l,hl⟩
    obtain ⟨g,hg⟩ := extendIso C f
    exact flip_of_swap hk g ((hg ⟨Sum.inl p,hp⟩).trans (congrArg Subtype.val hf))
  · intro hf x y
    obtain ⟨f,h⟩ := (vertex_iff_flip hk).mpr hf x.val y.val
    obtain ⟨g,hg⟩ := restrictIso C f x (h.symm ▸ y.prop)
    exact ⟨g,Subtype.ext ((hg x).trans h)⟩

theorem Generated.det {w : Frame F} (h : Generated w) : w.det = 1 := by
  induction h with
  | start => simp [Frame.det, identityFrame]
  | @next w h p s ih =>
    have eq := Frame.word_det w p [s]
    exact eq.trans ih

theorem symmetric_precision (F : Type*) [Field F] (hk : 2 ≤ k) (ho : k%4 ≠ 3) :
    ∃ f : Auto F k, Flip f := by
  apply flip_of_paired hk
  intro w v u z hw hv hu hz ha hb h
  exact (flag_jet hk hu.balanced hz.balanced).mpr
    (flagjet_mirror hk ho hw.balanced hv.balanced hw.det hv.det ha hb
      ((flag_jet hk hw.balanced hv.balanced).mp h))

end Fan
