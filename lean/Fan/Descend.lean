import Fan.Flip
import Fan.Order
import Fan.Dual

noncomputable section
namespace Fan
open Ustimenko PowerSeries SimpleGraph
variable {F : Type*} [Field F]

private theorem mirror_symm {w v : Frame F} (h : Mirror w v) : Mirror v w :=
  ⟨h.2.1.symm,h.1.symm,h.2.2.2,h.2.2.1⟩

private theorem same_side {k : ℕ} {w v : Frame F} {p q : Bool}
    (h : w.endpt k p = v.endpt k q) : p = q := by
  cases p <;> cases q <;> simp_all [Frame.endpt]

private theorem step_label {k : ℕ} (hk : 1 ≤ k) {w : Frame F}
    (hw : w.balanced) (p : Bool) (s : F) :
    label ((w.step p s).endpt k (!p)) = label (w.endpt k (!p)) + s := by
  rw [label_endpt hk,label_endpt hk]
  cases p <;> simp [Frame.step,Frame.lower_x w hw.1,Frame.upper_m w hw.1]

private def Rel (k : ℕ) (x y : Vertex F k) : Prop :=
  ∃ w v : Frame F, ∃ p : Bool, Generated w ∧ Generated v ∧ Mirror w v ∧
    w.endpt k p = x ∧ v.endpt k (!p) = y

private theorem rel_symm {k : ℕ} {x y : Vertex F k} (h : Rel k x y) : Rel k y x := by
  obtain ⟨w,v,p,hw,hv,hm,hx,hy⟩ := h
  exact ⟨v,w,!p,hv,hw,mirror_symm hm,hy,by simpa using hx⟩

private theorem rel_unique {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ {w v u z : Frame F}, Generated w → Generated v → Generated u → Generated z →
      Mirror w u → Mirror v z → EqualFlag k w v → EqualFlag k u z)
    {x y z : Vertex F k} (hy : Rel k x y) (hz : Rel k x z) : y = z := by
  obtain ⟨w,u,p,hw,hu,hm,hx,hy⟩ := hy
  obtain ⟨v,z',q,hv,hz,hn,hx',hz'⟩ := hz
  have hpq : p = q := same_side (hx.trans hx'.symm)
  subst q
  let s := -label (w.endpt k (!p))
  let t := -label (v.endpt k (!p))
  have ef : EqualFlag k (w.step p s) (v.step p t) := by
    have eo : (w.step p s).endpt k (!p) = (v.step p t).endpt k (!p) := by
      apply neighbors_unique hk hw.balanced p (adj_step hw.balanced p s k)
      · rw [hx.trans hx'.symm]
        exact adj_step hv.balanced p t k
      · rw [step_label hk hw.balanced,step_label hk hv.balanced]
        simp [s,t]
    intro a
    cases p <;> cases a
    · simpa only [step_fixes hw.balanced,step_fixes hv.balanced] using hx.trans hx'.symm
    · exact eo
    · exact eo
    · simpa only [step_fixes hw.balanced,step_fixes hv.balanced] using hx.trans hx'.symm
  have ee := h (hw.next p s) (hv.next p t) (hu.next (!p) s) (hz.next (!p) t)
    (mirror_step hm p s) (mirror_step hn p t) ef (!p)
  rw [step_fixes hu.balanced,step_fixes hz.balanced] at ee
  exact hy.symm.trans (ee.trans hz')

private theorem rel_adj {k : ℕ} {x y z : Vertex F k} (h : Rel k x y)
    (ha : (graph F k).Adj x z) : ∃ t, Rel k z t ∧ (graph F k).Adj y t := by
  obtain ⟨w,v,p,hw,hv,hm,hx,hy⟩ := h
  obtain ⟨s,hs⟩ := lift_adj hw.balanced p (hx.symm ▸ ha)
  refine ⟨(v.step (!p) s).endpt k p, ?_, ?_⟩
  · exact ⟨w.step p s,v.step (!p) s,!p,hw.next p s,hv.next (!p) s,
      mirror_step hm p s, hs, by simp⟩
  · rw [← hy]
    simpa using adj_step hv.balanced (!p) s k

private def descendMap (k : ℕ) (x : Vertex F k) : Vertex F k :=
  by
    classical
    exact if h : ∃ y, Rel k x y then Classical.choose h else x

private theorem descendMap_rel {k : ℕ} {x y : Vertex F k}
    (h : Rel k x y) : Rel k x (descendMap k x) := by
  unfold descendMap
  split
  · exact Classical.choose_spec _
  · rename_i hn
    exact False.elim (hn ⟨y,h⟩)

private theorem descendMap_eq {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ {w v u z : Frame F}, Generated w → Generated v → Generated u → Generated z →
      Mirror w u → Mirror v z → EqualFlag k w v → EqualFlag k u z)
    {x y : Vertex F k} (hy : Rel k x y) : descendMap k x = y :=
  rel_unique hk h (descendMap_rel hy) hy

private theorem descendMap_invol {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ {w v u z : Frame F}, Generated w → Generated v → Generated u → Generated z →
      Mirror w u → Mirror v z → EqualFlag k w v → EqualFlag k u z) :
    Function.Involutive (descendMap (F := F) k) := by
  intro x
  by_cases hx : ∃ y, Rel k x y
  · obtain ⟨y,hy⟩ := hx
    rw [descendMap_eq hk h hy]
    exact descendMap_eq hk h (rel_symm hy)
  · simp [descendMap,hx]

private theorem descendMap_adj {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ {w v u z : Frame F}, Generated w → Generated v → Generated u → Generated z →
      Mirror w u → Mirror v z → EqualFlag k w v → EqualFlag k u z)
    {x y : Vertex F k} (ha : (graph F k).Adj x y) :
    (graph F k).Adj (descendMap k x) (descendMap k y) := by
  by_cases hx : ∃ z, Rel k x z
  · obtain ⟨z,hz⟩ := hx
    obtain ⟨t,ht,he⟩ := rel_adj hz ha
    simpa only [descendMap_eq hk h hz,descendMap_eq hk h ht] using he
  · have hy : ¬ ∃ z, Rel k y z := by
      rintro ⟨z,hz⟩
      obtain ⟨t,ht,_⟩ := rel_adj hz ha.symm
      exact hx ⟨t,ht⟩
    simpa [descendMap,hx,hy] using ha

theorem flip_of_paired {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ {w v u z : Frame F}, Generated w → Generated v → Generated u → Generated z →
      Mirror w u → Mirror v z → EqualFlag k w v → EqualFlag k u z) :
    ∃ f : Auto F k, Flip f := by
  have hi := descendMap_invol (by omega : 1 ≤ k) h
  let f : Auto F k :=
    { toEquiv := ⟨descendMap k,descendMap k,hi,hi⟩
      map_rel_iff' := by
        intro x y
        constructor
        · intro he
          change (graph F k).Adj (descendMap k x) (descendMap k y) at he
          have he' := descendMap_adj (by omega) h he
          rw [hi x, hi y] at he'
          exact he'
        · exact descendMap_adj (by omega) h }
  refine ⟨f, ?_⟩
  intro p
  apply descendMap_eq (by omega) h
  exact ⟨identityFrame F,identityFrame F,p,Generated.start,Generated.start,
    by simp [Mirror,identityFrame],rfl,rfl⟩

end Fan
