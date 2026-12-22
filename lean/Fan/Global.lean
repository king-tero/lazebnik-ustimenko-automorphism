import Fan.Flip
import Fan.Flag

noncomputable section
namespace Fan
open Ustimenko SimpleGraph
variable {F : Type*} [Field F] {k r : ℕ}

private def Translates (f : Auto F k) : Prop :=
  (∃ a, ∀ p, ∃ q, f (.inl p) = .inl q ∧ extend q 1 = extend p 1 + a) ∧
  (∃ b, ∀ l, ∃ m, f (.inr l) = .inr m ∧ extend m 1 = extend l 1 + b)

private theorem translates_point {f : Auto F k} (h : Translates f) (p : Fin k → F) :
    ∃ q, f.symm (.inl p) = .inl q := by
  obtain ⟨z,hz⟩ := f.surjective (.inl p)
  cases z with
  | inl q =>
    refine ⟨q, f.injective ?_⟩
    simpa using hz.symm
  | inr l =>
    obtain ⟨m,hm,_⟩ := h.2.choose_spec l
    rw [hm] at hz
    contradiction

private theorem translates_line {f : Auto F k} (h : Translates f) (l : Fin k → F) :
    ∃ m, f.symm (.inr l) = .inr m := by
  obtain ⟨z,hz⟩ := f.surjective (.inr l)
  cases z with
  | inr m =>
    refine ⟨m, f.injective ?_⟩
    simpa using hz.symm
  | inl p =>
    obtain ⟨q,hq,_⟩ := h.1.choose_spec p
    rw [hq] at hz
    contradiction

private theorem translates_eq_point {f : Auto F k} (h : Translates f)
    (p q : Fin k → F) : label (f (.inl p)) = label (f (.inl q)) ↔ extend p 1 = extend q 1 := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨p',hp,hp'⟩ := ha p
  obtain ⟨q',hq,hq'⟩ := ha q
  simp only [hp,hq,label,hp',hq',add_left_inj]

private theorem translates_eq_line {f : Auto F k} (h : Translates f)
    (p q : Fin k → F) : label (f (.inr p)) = label (f (.inr q)) ↔ extend p 1 = extend q 1 := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨p',hp,hp'⟩ := ha p
  obtain ⟨q',hq,hq'⟩ := ha q
  simp only [hp,hq,label,hp',hq',add_left_inj]

private theorem move_translates (hr : 3 ≤ r) (v w : Fin (4*r-5) → F)
    (h : (graph F (4*r-5)).Adj (.inl v) (.inr w)) :
    ∃ f : Auto F (4*r-5), f (root F (4*r-5) true) = .inl v ∧
      f (root F (4*r-5) false) = .inr w ∧ Translates f := by
  obtain ⟨f,hp,hl,ht,hu⟩ := move_flag_labels hr v w h
  exact ⟨f,hp,hl,⟨extend v 1,ht⟩,⟨extend w 1,hu⟩⟩

private theorem image_point {v : Fin k → F} {z : Vertex F k}
    (h : (graph F k).Adj (.inr v) z) : ∃ x, z = .inl x := by
  cases he : z with
  | inl x => exact ⟨x,rfl⟩
  | inr x => rw [he] at h; exact False.elim h

private theorem local_point (hr : 3 ≤ r)
    (loc : ∀ g : Auto F (4*r-5), Flip g → Local g)
    (f : Auto F (4*r-5)) (v V : Fin (4*r-5) → F)
    (hv : f (.inl v) = .inr V)
    {w x u y : Fin (4*r-5) → F}
    (hw : (graph F (4*r-5)).Adj (.inl v) (.inr w))
    (hx : (graph F (4*r-5)).Adj (.inr w) (.inl x))
    (hu : (graph F (4*r-5)).Adj (.inl v) (.inr u))
    (hy : (graph F (4*r-5)).Adj (.inr u) (.inl y))
    (he : extend x 1 = extend y 1) :
    label (f (.inl x)) = label (f (.inl y)) := by
  obtain ⟨a,ha,hb,ht⟩ := move_translates hr v w hw
  have hwf := f.map_rel_iff.mpr hw
  rw [hv] at hwf
  obtain ⟨W,hW⟩ : ∃ W, f (.inr w) = .inl W := by
    cases hfw : f (.inr w) with
    | inl W => exact ⟨W,rfl⟩
    | inr W => rw [hfw] at hwf; exact False.elim hwf
  obtain ⟨b,hc,hd,hs⟩ := move_translates hr W V (by
    have hh := f.map_rel_iff.mpr hw
    simpa only [hv,hW] using hh.symm)
  let g := (a.trans f).trans b.symm
  have hg : Flip g := by
    intro p
    cases p
    · change b.symm (f (a (root F (4*r-5) false))) = root F (4*r-5) true
      rw [hb,hW,← hc]
      exact b.symm_apply_apply _
    · change b.symm (f (a (root F (4*r-5) true))) = root F (4*r-5) false
      rw [ha,hv,← hd]
      exact b.symm_apply_apply _
  obtain ⟨w',hw'⟩ := translates_line ht w
  obtain ⟨u',hu'⟩ := translates_line ht u
  obtain ⟨x',hx'⟩ := translates_point ht x
  obtain ⟨y',hy'⟩ := translates_point ht y
  have ax : a (.inl x') = .inl x := by rw [← hx']; exact a.apply_symm_apply _
  have ay : a (.inl y') = .inl y := by rw [← hy']; exact a.apply_symm_apply _
  have aw : a (.inr w') = .inr w := by rw [← hw']; exact a.apply_symm_apply _
  have au : a (.inr u') = .inr u := by rw [← hu']; exact a.apply_symm_apply _
  have he' : label (.inl x' : Vertex F (4*r-5)) = label (.inl y') := by
    apply (translates_eq_point ht x' y').mp
    simpa only [ax,ay,label] using he
  have hw0 : (graph F (4*r-5)).Adj (root F (4*r-5) true) (.inr w') :=
    a.map_rel_iff.mp (by simpa only [ha,aw] using hw)
  have hu0 : (graph F (4*r-5)).Adj (root F (4*r-5) true) (.inr u') :=
    a.map_rel_iff.mp (by simpa only [ha,au] using hu)
  have hh := loc g hg hw0
    (a.map_rel_iff.mp (by simpa only [aw,ax] using hx)) hu0
    (a.map_rel_iff.mp (by simpa only [au,ay] using hy)) he'
  change label (b.symm (f (a (.inl x')))) = label (b.symm (f (a (.inl y')))) at hh
  rw [ax,ay] at hh
  obtain ⟨X,hX⟩ : ∃ X, f (.inl x) = .inr X := by
    have h := f.map_rel_iff.mpr hx
    rw [hW] at h
    cases hf : f (.inl x) with
    | inl X => rw [hf] at h; exact False.elim h
    | inr X => exact ⟨X,rfl⟩
  obtain ⟨U,hU⟩ : ∃ U, f (.inr u) = .inl U := by
    have h := f.map_rel_iff.mpr hu
    rw [hv] at h
    cases hf : f (.inr u) with
    | inl U => exact ⟨U,rfl⟩
    | inr U => rw [hf] at h; exact False.elim h
  obtain ⟨Y,hY⟩ : ∃ Y, f (.inl y) = .inr Y := by
    have h := f.map_rel_iff.mpr hy
    rw [hU] at h
    cases hf : f (.inl y) with
    | inl Y => rw [hf] at h; exact False.elim h
    | inr Y => exact ⟨Y,rfl⟩
  rw [hX,hY] at hh ⊢
  obtain ⟨X',hX'⟩ := translates_line hs X
  obtain ⟨Y',hY'⟩ := translates_line hs Y
  have bx : b (.inr X') = .inr X := by rw [← hX']; exact b.apply_symm_apply _
  have by' : b (.inr Y') = .inr Y := by rw [← hY']; exact b.apply_symm_apply _
  rw [hX',hY'] at hh
  rw [← bx,← by']
  exact (translates_eq_line hs X' Y').mpr hh

private theorem local_line (hr : 3 ≤ r)
    (loc : ∀ g : Auto F (4*r-5), Flip g → Local g)
    (f : Auto F (4*r-5)) (v V : Fin (4*r-5) → F)
    (hv : f (.inr v) = .inl V)
    {w x u y : Fin (4*r-5) → F}
    (hw : (graph F (4*r-5)).Adj (.inr v) (.inl w))
    (hx : (graph F (4*r-5)).Adj (.inl w) (.inr x))
    (hu : (graph F (4*r-5)).Adj (.inr v) (.inl u))
    (hy : (graph F (4*r-5)).Adj (.inl u) (.inr y))
    (he : extend x 1 = extend y 1) :
    label (f (.inr x)) = label (f (.inr y)) := by
  obtain ⟨W,hW⟩ : ∃ W, f (.inl w) = .inr W := by
    have h := f.map_rel_iff.mpr hw
    rw [hv] at h
    cases hf : f (.inl w) with
    | inl W => rw [hf] at h; exact False.elim h
    | inr W => exact ⟨W,rfl⟩
  obtain ⟨U,hU⟩ : ∃ U, f (.inl u) = .inr U := by
    have h := f.map_rel_iff.mpr hu
    rw [hv] at h
    cases hf : f (.inl u) with
    | inl U => rw [hf] at h; exact False.elim h
    | inr U => exact ⟨U,rfl⟩
  obtain ⟨X,hX⟩ := image_point (by simpa only [hW] using f.map_rel_iff.mpr hx)
  let Z := restrict (4*r-5) (neighborPoint (extend U) (extend X 1))
  have hZ : (graph F (4*r-5)).Adj (.inr U) (.inl Z) := (adj_line U (extend X 1)).symm
  have hZ' : extend Z 1 = extend X 1 :=
    (extend_restrict _ 1 (by omega) (by omega)).trans (neighborPoint_one _ _)
  have hu' : f.symm (.inr U) = .inl u := by
    apply f.injective
    simpa only [f.apply_symm_apply] using hU.symm
  obtain ⟨z,hz⟩ : ∃ z, f.symm (.inl Z) = .inr z := by
    have h := f.symm.map_rel_iff.mpr hZ
    rw [hu'] at h
    cases hf : f.symm (.inl Z) with
    | inl z => rw [hf] at h; exact False.elim h
    | inr z => exact ⟨z,rfl⟩
  have hv' : f.symm (.inl V) = .inr v := by
    apply f.injective
    simpa only [f.apply_symm_apply] using hv.symm
  have hlabel := local_point hr loc f.symm V v hv'
    (by simpa only [hv,hW] using f.map_rel_iff.mpr hw)
    (by simpa only [hW,hX] using f.map_rel_iff.mpr hx)
    (by simpa only [hv,hU] using f.map_rel_iff.mpr hu) hZ hZ'.symm
  have hxx : f.symm (.inl X) = .inr x := by
    apply f.injective
    simpa only [f.apply_symm_apply] using hX.symm
  rw [hxx,hz] at hlabel
  have hzadj : (graph F (4*r-5)).Adj (.inl u) (.inr z) := by
    simpa only [hu',hz] using f.symm.map_rel_iff.mpr hZ
  have hzy : z = y := by
    have hzz : extend z 1 = extend y 1 := hlabel.symm.trans he
    have hh := incident_line_unique hzadj hy hzz
    exact (restrict_extend z).symm.trans ((restrict_congr hh).trans (restrict_extend y))
  have fz : f (.inr z) = .inl Z := by rw [← hz]; exact f.apply_symm_apply _
  rw [hX,← hzy,fz]
  exact hZ'.symm

private def color : Vertex F k → Bool
  | .inl _ => true
  | .inr _ => false

private theorem color_endpt (w : Frame F) (p : Bool) : color (w.endpt k p) = p := by
  cases p <;> rfl

private theorem color_adj {x y : Vertex F k} (h : (graph F k).Adj x y) :
    color x = !color y := by
  cases x <;> cases y <;> first | rfl | exact False.elim h

private theorem generated_color {f : Auto F k} (hf : Flip f) {w : Frame F}
    (hw : Generated w) : ∀ p, color (f (w.endpt k p)) = !p := by
  induction hw with
  | start =>
    intro p
    rw [show (identityFrame F).endpt k p = root F k p from rfl,hf p]
    exact color_endpt _ _
  | @next w hw q a ih =>
    intro p
    by_cases he : p = q
    · subst p
      rw [step_fixes hw.balanced,ih]
    · have he' : p = !q := by cases p <;> cases q <;> simp_all
      subst p
      have hh := color_adj (f.map_rel_iff.mpr (adj_flip (Frame.step_balanced hw.balanced q a) q k))
      rw [step_fixes hw.balanced,ih] at hh
      cases q <;> simpa using hh.symm

theorem local_everywhere (hr : 3 ≤ r)
    (loc : ∀ g : Auto F (4*r-5), Flip g → Local g)
    {f : Auto F (4*r-5)} (hf : Flip f) :
    ∀ {w : Frame F}, Generated w → ∀ p {a x b y : Vertex F (4*r-5)},
      (graph F (4*r-5)).Adj (w.endpt (4*r-5) p) a →
      (graph F (4*r-5)).Adj a x →
      (graph F (4*r-5)).Adj (w.endpt (4*r-5) p) b →
      (graph F (4*r-5)).Adj b y →
      label x = label y → label (f x) = label (f y) := by
  intro w hw p a x b y ha hx hb hy he
  have hc := generated_color hf hw p
  generalize hv : w.endpt (4*r-5) p = v at *
  have hp : color v = p := by rw [← hv,color_endpt]
  cases v with
  | inl v =>
    have hvf : ∃ V, f (.inl v) = .inr V := by
      cases h : f (.inl v) with
      | inl V => simp only [h,color] at hc; rw [← hp] at hc; contradiction
      | inr V => exact ⟨V,rfl⟩
    obtain ⟨V,hV⟩ := hvf
    cases a with
    | inl a => exact False.elim ha
    | inr a => cases b with
      | inl b => exact False.elim hb
      | inr b => cases x with
        | inr x => exact False.elim hx
        | inl x => cases y with
          | inr y => exact False.elim hy
          | inl y => exact local_point hr loc f v V hV ha hx hb hy he
  | inr v =>
    have hvf : ∃ V, f (.inr v) = .inl V := by
      cases h : f (.inr v) with
      | inr V => simp only [h,color] at hc; rw [← hp] at hc; contradiction
      | inl V => exact ⟨V,rfl⟩
    obtain ⟨V,hV⟩ := hvf
    cases a with
    | inr a => exact False.elim ha
    | inl a => cases b with
      | inr b => exact False.elim hb
      | inl b => cases x with
        | inl x => exact False.elim hx
        | inr x => cases y with
          | inl y => exact False.elim hy
          | inr y => exact local_line hr loc f v V hV ha hx hb hy he

end Fan
