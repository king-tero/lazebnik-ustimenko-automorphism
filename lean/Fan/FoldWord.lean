import Fan.Basic

/-! Alternating words can be doubled by reversal or joined across a shared shear. -/

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F] {r : ℕ}

def revMat (w : Frame F) : Frame F := ⟨w.d, w.b, w.c, w.a⟩

private theorem append_word (w : Frame F) (u : Bool) (l m : List F) :
    w.word u (l ++ m) = (w.word u l).word (side u l.length) m := by
  induction l generalizing u w with
  | nil => rfl
  | cons a l ih =>
    have hs : side u (l.length+1) = side (!u) l.length := by
      cases u <;> unfold side <;> split_ifs <;> first | rfl | omega
    simp only [List.cons_append, Frame.word, ih, List.length_cons, hs]

private theorem rev_step (v : Frame F) (u : Bool) (a : F) :
    revMat (((identityFrame F).step u a).product v) = (revMat v).step u a := by
  cases u <;> ext1 <;>
    simp [revMat, identityFrame, Frame.product, Frame.step, Frame.lower, Frame.upper] <;> ring

private theorem reverse_word (u : Bool) (l : List F) :
    (identityFrame F).word (side (!u) l.length) l.reverse =
      revMat ((identityFrame F).word u l) := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    have hs : side (!u) (l.length+1) = side u l.length := by
      cases u <;> unfold side <;> split_ifs <;> first | rfl | omega
    have ht : side (side u l.length) l.reverse.length = u := by
      simp [side]
      split <;> simp_all
    have e := rev_step ((identityFrame F).word (!u) l) u a
    rw [Frame.product_word, Frame.product_identity] at e
    have h := ih (!u)
    rw [Bool.not_not] at h
    rw [List.length_cons, hs, List.reverse_cons, append_word, ht, h]
    exact e.symm

theorem folded {l : List F} (hr : 2 ≤ r) (hl : Good r l) :
    ∃ t : List F, Good (2*r) t ∧
      (identityFrame F).word false t =
        ((revMat ((identityFrame F).word false l)).upper 1).product
          ((identityFrame F).word false l) := by
  refine ⟨l.reverse ++ 1 :: l, ⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_cons, hl.1]
    omega
  · intro x hx
    simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact hl.2 x h
    · exact one_ne_zero
    · exact hl.2 x h
  · have odd := hl.1
    have hs : side false l.reverse.length = true := by
      rw [List.length_reverse]; unfold side; split <;> first | rfl | omega
    have h := reverse_word false l
    rw [show side (!false) l.length = false by unfold side; split <;> first | rfl | omega] at h
    rw [append_word, hs, h, Frame.word, Frame.product_word, Frame.product_identity]
    rfl

theorem merged {l m : List F} (hr : 2 ≤ r) (hl : Good r l) (hm : Good r m)
    (hc : (((identityFrame F).word false l).product
      ((identityFrame F).word false m)).c = X^(2*r-1)) :
    ∃ t : List F, Good (2*r-1) t ∧
      (identityFrame F).word false t =
        ((identityFrame F).word false l).product ((identityFrame F).word false m) := by
  have hlen := hl.1
  have mlen := hm.1
  have hne : l ≠ [] := by intro h; rw [h, List.length_nil] at hlen; omega
  obtain ⟨l, a, rfl⟩ : ∃ l' a, l = l' ++ [a] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  cases m with
  | nil => simp at mlen; omega
  | cons b m =>
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen mlen
    let t := l ++ (a+b) :: m
    have ht : t.length = 2*(2*r-1)-1 := by
      simp only [t,List.length_append,List.length_cons]; omega
    have he : (identityFrame F).word false t =
        ((identityFrame F).word false (l ++ [a])).product
          ((identityFrame F).word false (b::m)) := by
      have hs : side false l.length = false := by
        unfold side; split <;> first | rfl | omega
      unfold t
      rw [Frame.product_word, Frame.product_identity, append_word, append_word, hs]
      have lower_add (p : Frame F) : (p.lower a).lower b = p.lower (a+b) := by
        ext1 <;> simp [Frame.lower, add_mul] <;> ring
      simp only [Frame.word,Frame.step, Bool.false_eq_true, ↓reduceIte, lower_add]
    have hprod : t.prod ≠ 0 := by
      rw [← tail_top (r := 2*r-1) (by omega : t.length+1=2*(2*r-1)), he, hc]
      simp
    refine ⟨t, ⟨ht, ?_⟩, he⟩
    intro z hz heq
    subst z
    exact hprod (List.prod_eq_zero hz)

end Fan
