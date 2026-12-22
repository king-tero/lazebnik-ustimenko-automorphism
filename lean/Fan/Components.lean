import Fan.Basic

/-! Transitivity on unordered edges and the passage to individual components. -/

namespace Fan
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def vertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ f : G ≃g G, f x = y

def edgeTransitive (G : SimpleGraph V) : Prop :=
  ∀ x y u v : V, G.Adj x y → G.Adj u v → ∃ f : G ≃g G,
    (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)

def semisymmetric (G : SimpleGraph V) (q : ℕ) : Prop :=
  (∀ x : V, Nat.card (G.neighborSet x) = q) ∧ edgeTransitive G ∧ ¬ vertexTransitive G

variable (C : G.ConnectedComponent)

def neighbors (x : C) : C.toSimpleGraph.neighborSet x ≃ G.neighborSet x.val where
  toFun w := ⟨w.val.val, w.prop⟩
  invFun w := ⟨⟨w.val, C.mem_supp_of_adj_mem_supp x.prop w.prop⟩, w.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrictIso (f : G ≃g G) (x : C) (hx : f x.val ∈ C.supp) :
    ∃ g : C.toSimpleGraph ≃g C.toSimpleGraph, ∀ y : C, (g y).val = f y.val := by
  have h (v : V) : v ∈ C.supp ↔ f v ∈ C.supp := by
    have h' : G.connectedComponentMk v = G.connectedComponentMk x.val ↔
        G.connectedComponentMk (f v) = G.connectedComponentMk (f x.val) := by
      rw [ConnectedComponent.eq, ConnectedComponent.eq, Iso.reachable_iff]
    rw [show G.connectedComponentMk x.val = C from x.prop,
      show G.connectedComponentMk (f x.val) = C from hx] at h'
    exact h'
  let g : C.toSimpleGraph ≃g C.toSimpleGraph :=
    { toEquiv := Equiv.subtypeEquiv f.toEquiv h
      map_rel_iff' := fun {_ _} => f.map_rel_iff }
  exact ⟨g, fun _ => rfl⟩

theorem extendIso (f : C.toSimpleGraph ≃g C.toSimpleGraph) :
    ∃ g : G ≃g G, ∀ y : C, g y.val = (f y).val := by
  classical
  let e : Equiv.Perm V := Equiv.Perm.ofSubtype (p := fun v => v ∈ C.supp) f.toEquiv
  have hin {v : V} (hv : v ∈ C.supp) : e v = (f ⟨v,hv⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem f.toEquiv hv
  have hout {v : V} (hv : v ∉ C.supp) : e v = v :=
    Equiv.Perm.ofSubtype_apply_of_not_mem f.toEquiv hv
  have hmap {v w : V} : G.Adj (e v) (e w) ↔ G.Adj v w := by
    by_cases hv : v ∈ C.supp <;> by_cases hw : w ∈ C.supp
    · rw [hin hv, hin hw]
      exact f.map_rel_iff
    · rw [hin hv, hout hw]
      exact iff_of_false
        (fun h => hw (C.mem_supp_of_adj_mem_supp (f ⟨v,hv⟩).prop h))
        (fun h => hw (C.mem_supp_of_adj_mem_supp hv h))
    · rw [hout hv, hin hw]
      exact iff_of_false
        (fun h => hv (C.mem_supp_of_adj_mem_supp (f ⟨w,hw⟩).prop h.symm))
        (fun h => hv (C.mem_supp_of_adj_mem_supp hw h.symm))
    · rw [hout hv, hout hw]
  exact ⟨{ toEquiv := e, map_rel_iff' := hmap }, fun y => hin y.prop⟩

theorem edgeTransitive.component (h : edgeTransitive G) : edgeTransitive C.toSimpleGraph := by
  intro x y u v hxy huv
  obtain ⟨f,hf⟩ := h x.val y.val u.val v.val hxy huv
  have hx : f x.val ∈ C.supp := by
    rcases hf with h | h
    · rw [h.1]; exact u.prop
    · rw [h.1]; exact v.prop
  obtain ⟨g,hg⟩ := restrictIso C f x hx
  refine ⟨g, ?_⟩
  simpa only [← Subtype.coe_inj, hg] using hf

theorem Route.map {n : ℕ} {x y z w : V} (f : G ≃g G)
    (h : Route G x y n z w) : Route G (f x) (f y) n (f z) (f w) := by
  induction h with
  | stop he => exact .stop (f.map_rel_iff.mpr he)
  | more he hne _ ih => exact .more (f.map_rel_iff.mpr he) (f.injective.ne hne) ih

theorem HasFan.map {n : ℕ} {x : V} (f : G ≃g G) (h : HasFan G n x) :
    HasFan G n (f x) := by
  obtain ⟨z, ha, hb⟩ := h
  refine ⟨f z, ?_, ?_⟩
  · intro w hw
    obtain ⟨w, rfl⟩ := f.surjective w
    obtain ⟨y, hy⟩ := ha w (f.map_rel_iff.mp hw)
    exact ⟨f y, hy.map f⟩
  · intro y hy
    obtain ⟨y, rfl⟩ := f.surjective y
    obtain ⟨w, hw⟩ := hb y (f.map_rel_iff.mp hy)
    exact ⟨f w, hw.map f⟩

open Ustimenko
variable {F : Type*} [Field F] {k : ℕ}

theorem adj_point (p : Fin k → F) (m : F) :
    (graph F k).Adj (.inl p) (.inr (restrict k (neighborLine (extend p) m))) := by
  exact (incident_congr (show Agree k (extend p) (extend p) from fun _ _ _ => rfl)
    (extend_restrict _)).mpr (neighborLine_incident _ _ _)

theorem adj_line (l : Fin k → F) (x : F) :
    (graph F k).Adj (.inl (restrict k (neighborPoint (extend l) x))) (.inr l) := by
  exact (incident_congr (extend_restrict _)
    (show Agree k (extend l) (extend l) from fun _ _ _ => rfl)).mpr
      (neighborPoint_incident _ _ _)

theorem regular (hk : 1 ≤ k) (v : Vertex F k) :
    Nat.card ((graph F k).neighborSet v) = Nat.card F := by
  cases v with
  | inl p =>
    let e : F ≃ (graph F k).neighborSet (.inl p) :=
      { toFun m := ⟨.inr _, adj_point p m⟩
        invFun w := Sum.elim (fun v => extend v 1) (fun v => extend v 1) w.val
        left_inv m := (extend_restrict _ 1 le_rfl hk).trans (neighborLine_one _ m)
        right_inv := by
          rintro ⟨l|l,h⟩
          · exact False.elim h
          · have he := incident_line_unique
              (neighborLine_incident k (extend p) (extend l 1)) h (neighborLine_one _ _)
            exact Subtype.ext (congrArg Sum.inr ((restrict_congr he).trans (restrict_extend l))) }
    exact Nat.card_congr e.symm
  | inr l =>
    let e : F ≃ (graph F k).neighborSet (.inr l) :=
      { toFun x := ⟨.inl _, adj_line l x⟩
        invFun w := Sum.elim (fun v => extend v 1) (fun v => extend v 1) w.val
        left_inv x := (extend_restrict _ 1 le_rfl hk).trans (neighborPoint_one _ x)
        right_inv := by
          rintro ⟨p|p,h⟩
          · have he := incident_point_unique
              (neighborPoint_incident k (extend l) (extend p 1)) h (neighborPoint_one _ _)
            exact Subtype.ext (congrArg Sum.inl ((restrict_congr he).trans (restrict_extend p)))
          · exact False.elim h }
    exact Nat.card_congr e.symm

end Fan
