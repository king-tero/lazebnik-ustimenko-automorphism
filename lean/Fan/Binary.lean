import Fan.Flip
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

noncomputable section
namespace Fan
open SimpleGraph Ustimenko

private theorem cycle_index_succ {V : Type*} {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hc : c.IsCycle) [NeZero c.length] (i : Fin c.length) :
    c.getVert (i + 1 : Fin c.length).val = c.getVert (i.val + 1) := by
  have hn := hc.three_le_length
  by_cases hi : i.val + 1 < c.length
  · congr 1
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < c.length by omega), Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = c.length := by omega
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < c.length by omega), he]

private theorem cycle_index_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hg : G.IsCycles) {v : V} (c : G.Walk v v) (hc : c.IsCycle)
    (i j : Fin c.length) :
    G.Adj (c.getVert i.val) (c.getVert j.val) ↔
      (cycleGraph c.length).Adj i j := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hn := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hinj : Function.Injective (fun a : Fin c.length => c.getVert a.val) := by
    intro a b h
    apply Fin.ext
    exact hc.getVert_injOn' (by simp; omega) (by simp; omega) h
  have hsucc (a : Fin c.length) : G.Adj (c.getVert a.val) (c.getVert (a+1 : Fin c.length).val) := by
    rw [cycle_index_succ c hc a]
    exact c.adj_getVert_succ a.isLt
  have hfin : ∀ a b : Fin c.length,
      (cycleGraph c.length).Adj a b ↔ a-b = 1 ∨ b-a = 1 := by
    intro a b
    rw [cycleGraph_adj']
    simp only [Fin.ext_iff]
    simp [Nat.mod_eq_of_lt (show 1 < c.length by omega)]
  rw [hfin]
  constructor
  · intro hij
    have hv : c.getVert i.val ∈ c.toSubgraph.verts := by
      exact c.mem_verts_toSubgraph.mpr (c.getVert_mem_support _)
    have he := (hc.adj_toSubgraph_iff_of_isCycles hg hv (c.getVert j.val)).mpr hij
    rw [Walk.toSubgraph_adj_iff] at he
    obtain ⟨a, he, ha⟩ := he
    let b : Fin c.length := ⟨a, ha⟩
    have hb : c.getVert (a+1) = c.getVert (b+1 : Fin c.length).val := (cycle_index_succ c hc b).symm
    rw [hb] at he
    rcases Sym2.eq_iff.mp he with he | he
    · have hbi : b = i := hinj he.1
      have hbj : b+1 = j := hinj he.2
      right
      rw [← hbi, ← hbj]
      abel
    · have hbj : b = j := hinj he.1
      have hbi : b+1 = i := hinj he.2
      left
      rw [← hbi, ← hbj]
      abel
  · rintro (h | h)
    · have he : i = j+1 := by
        calc i = (i-j)+j := by abel
             _ = j+1 := by rw [h]; abel
      rw [he]
      exact (hsucc j).symm
    · have he : j = i+1 := by
        calc j = (j-i)+i := by abel
             _ = i+1 := by rw [h]; abel
      rw [he]
      exact hsucc i

private theorem cycle_component_iso {V : Type*} [Finite V] {G : SimpleGraph V}
    (hg : G.IsCycles) (C : G.ConnectedComponent) {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) (hs : c.toSubgraph.verts = C.supp) :
    Nonempty (cycleGraph c.length ≃g C.toSimpleGraph) := by
  classical
  let t : Fin c.length → C := fun i => ⟨c.getVert i.val, by
    change c.getVert i.val ∈ C.supp
    rw [← hs]
    exact c.mem_verts_toSubgraph.mpr (c.getVert_mem_support _)⟩
  have ht : Function.Bijective t := by
    constructor
    · intro a b h
      apply Fin.ext
      apply hc.getVert_injOn' (by simp; omega) (by simp; omega)
      exact congrArg Subtype.val h
    · intro x
      have hx : x.val ∈ c.support := by
        apply c.mem_verts_toSubgraph.mp
        rw [hs]
        exact x.prop
      obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hh : i < c.length
      · exact ⟨⟨i, hh⟩, Subtype.ext hi⟩
      · have he : i = c.length := by omega
        refine ⟨⟨0, by have := hc.three_le_length; omega⟩, Subtype.ext ?_⟩
        change c.getVert 0 = x.val
        simpa [he] using hi
  exact ⟨{ toEquiv := Equiv.ofBijective t ht
           map_rel_iff' := fun {i j} => (cycle_index_adj hg c hc i j) }⟩

private theorem cycle_reflection {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ f : cycleGraph n ≃g cycleGraph n, f i = j ∧ f j = i := by
  have : NeZero n := ⟨by omega⟩
  let e : Equiv.Perm (Fin n) :=
    { toFun := fun a => i+j-a
      invFun := fun a => i+j-a
      left_inv := fun a => by simp only [sub_sub_cancel]
      right_inv := fun a => by simp only [sub_sub_cancel] }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_, ?_⟩
  · intro a b
    simp only [cycleGraph_adj']
    change ((i+j-a)-(i+j-b)).val = 1 ∨ ((i+j-b)-(i+j-a)).val = 1 ↔ _
    rw [show (i+j-a)-(i+j-b) = b-a by abel,
      show (i+j-b)-(i+j-a) = a-b by abel]
    exact or_comm
  · change i+j-i = j
    abel
  · change i+j-j = i
    abel

theorem cycles_swap {V : Type*} [Finite V] {G : SimpleGraph V}
    (hg : G.IsCycles) {x y : V} (hxy : G.Adj x y) :
    ∃ f : G ≃g G, f x = y ∧ f y = x := by
  classical
  let C := G.connectedComponentMk x
  let X : C := ⟨x, rfl⟩
  let Y : C := ⟨y, C.mem_supp_of_adj_mem_supp X.prop hxy⟩
  obtain ⟨c, hc, hs⟩ := hg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp X.prop ⟨y, hxy⟩
  obtain ⟨e⟩ := cycle_component_iso hg C c hc hs
  obtain ⟨f, hfx, hfy⟩ := cycle_reflection hc.three_le_length (e.symm X) (e.symm Y)
  let g := (e.symm.trans f).trans e
  have hx : g X = Y := by
    change e (f (e.symm X)) = Y
    rw [hfx, e.apply_symm_apply]
  have hy : g Y = X := by
    change e (f (e.symm Y)) = X
    rw [hfy, e.apply_symm_apply]
  obtain ⟨g', he⟩ := extendIso C g
  refine ⟨g', ?_, ?_⟩
  · simpa [X, Y] using (he X).trans (congrArg Subtype.val hx)
  · simpa [X, Y] using (he Y).trans (congrArg Subtype.val hy)

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

theorem binary_flip (hk : 2 ≤ k) (hq : Fintype.card F = 2) :
    ∃ f : Auto F k, Flip f := by
  classical
  have hg : (graph F k).IsCycles := by
    intro v _
    rw [← Nat.card_coe_set_eq]
    exact (regular (by omega) v).trans (Nat.card_eq_fintype_card.trans hq)
  have he : (graph F k).Adj (root F k true) (root F k false) :=
    adj_flip identity_balanced true k
  obtain ⟨f, hf, hf'⟩ := cycles_swap hg he
  refine ⟨f, ?_⟩
  intro p
  cases p
  · exact hf'
  · exact hf

end Fan
