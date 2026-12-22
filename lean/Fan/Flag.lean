import Fan.Order

noncomputable section
namespace Fan
open Ustimenko PowerSeries SimpleGraph
variable {F : Type*} [Field F]

private theorem product_valid {u v : Frame F} (hu : u.valid) (hv : v.valid) :
    (u.product v).valid := by
  rcases hu with ⟨ha,hc,hd⟩
  rcases hv with ⟨ha',hc',hd'⟩
  simp only [Frame.valid, Frame.product, map_add, coeff_zero_eq_constantCoeff] at *
  simp [ha,hc,hd,ha',hc',hd']

private theorem product_balanced {u v : Frame F} (hu : u.balanced) (hv : v.balanced) :
    (u.product v).balanced := by
  apply (Frame.balanced_iff (product_valid hu.1 hv.1)).mpr
  have hd : (u.product v).det = u.det * v.det := by
    simp only [Frame.product, Frame.det]; ring
  rw [hd, coeff_one_mul, (Frame.balanced_iff hu.1).mp hu,
    (Frame.balanced_iff hv.1).mp hv]
  ring

private theorem jet_product {k : ℕ} {u v w : Frame F} (hw : w.valid)
    (h : FlagJet k u v) : FlagJet k (w.product u) (w.product v) := by
  rcases h with ⟨ha,hb,hc,hd⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simp only [Frame.product, map_add]
    rw [Frame.mul_coeff_congr j w.a u.a v.a (fun i hi => ha i (by omega)),
      Frame.mul_coeff_congr j w.b u.c v.c (fun i hi => hc i (by omega))]
  · intro j hj
    simp only [Frame.product, map_add]
    rw [Frame.mul_coeff_congr j w.a u.b v.b (fun i hi => hb i (by omega)),
      Frame.mul_coeff_congr j w.b u.d v.d (fun i hi => hd i (by omega))]
  · intro j hj
    simp only [Frame.product, map_add]
    rw [Frame.mul_coeff_congr_strict j w.c u.a v.a hw.2.1
        (fun i hi => ha i (by omega)),
      Frame.mul_coeff_congr j w.d u.c v.c (fun i hi => hc i (by omega))]
  · intro j hj
    simp only [Frame.product, map_add]
    rw [Frame.mul_coeff_congr_strict j w.c u.b v.b hw.2.1
        (fun i hi => hb i (by omega)),
      Frame.mul_coeff_congr j w.d u.d v.d (fun i hi => hd i (by omega))]

private theorem point_jet {k : ℕ} (hk : 2 ≤ k) {u v : Frame F}
    (hu : u.balanced) (hv : v.balanced) (hm : u.m = v.m)
    (h : Agree k u.point v.point) : FlagJet k u v := by
  have hx : u.x = v.x := by simpa using h 1 (by omega) (by omega)
  have ha : ∀ j, 4*j ≤ k+2 → coeff j u.a = coeff j v.a := by
    intro j hj
    by_cases hz : j = 0
    · simp [hz, hu.1.1, hv.1.1]
    have hi : 4*j-2 ≤ k := by omega
    have hd : (4*j-2)/4+1 = j := by omega
    have he : (4*j-2)%4 = 2 := by omega
    simpa [Frame.point, show 4*j-2 ≠ 1 by omega, hd, he] using h (4*j-2) (by omega) hi
  have hc : ∀ j, 4*j ≤ k+5 → coeff j u.c = coeff j v.c := by
    intro j hj
    by_cases h0 : j = 0
    · simp [h0, hu.1.2.1, hv.1.2.1]
    by_cases h1 : j = 1
    · simpa [h1, Frame.x] using hx
    have hi : 4*j-5 ≤ k := by omega
    have hd : (4*j-5)/4+2 = j := by omega
    have he : (4*j-5)%4 = 3 := by omega
    simpa [Frame.point, show 4*j-5 ≠ 1 by omega, hd, he] using h (4*j-5) (by omega) hi
  refine ⟨ha,?_,hc,?_⟩
  · intro j hj
    by_cases hz : j = 0
    · simpa [hz, Frame.m] using hm
    have hd : (4*j)/4 = j := by omega
    have hh := h (4*j) (by omega) (by omega)
    simp only [Frame.point, show 4*j ≠ 1 by omega, ↓reduceIte,
      show (4*j)%4 = 0 by omega, hd] at hh
    rw [hm, ha j (by omega)] at hh
    exact sub_right_inj.mp hh
  · intro j hj
    by_cases h0 : j = 0
    · simp [h0, hu.1.2.2, hv.1.2.2]
    by_cases h1 : j = 1
    · have e := hu.2
      rw [hx, hm, ha 1 (by omega)] at e
      have ee := hv.2
      simpa [h1] using (add_left_cancel (e.trans ee.symm))
    have hd : (4*j-3)/4+1 = j := by omega
    have hh := h (4*j-3) (by omega) (by omega)
    simp only [Frame.point, show 4*j-3 ≠ 1 by omega, ↓reduceIte,
      show (4*j-3)%4 = 1 by omega, hd] at hh
    rw [hm, hc j (by omega)] at hh
    exact sub_right_inj.mp hh

private theorem line_jet {k : ℕ} (hk : 2 ≤ k) {u v : Frame F}
    (hu : u.balanced) (hv : v.balanced) (hx : u.x = v.x)
    (h : Agree k u.line v.line) : FlagJet k u v := by
  have hm : u.m = v.m := by simpa using h 1 (by omega) (by omega)
  have hb : ∀ j, 4*j ≤ k → coeff j u.b = coeff j v.b := by
    intro j hj
    by_cases hz : j = 0
    · simpa [hz, Frame.m] using hm
    simpa [Frame.line, show 4*j ≠ 1 by omega] using h (4*j) (by omega) (by omega)
  have hd : ∀ j, 4*j ≤ k+3 → coeff j u.d = coeff j v.d := by
    intro j hj
    by_cases h0 : j = 0
    · simp [h0, hu.1.2.2, hv.1.2.2]
    by_cases h1 : j = 1
    · have hh := h 2 (by omega) (by omega)
      have ha : coeff 1 u.a = coeff 1 v.a := by
        simp only [Frame.line, show (2:ℕ) ≠ 1 by decide, ↓reduceIte,
          show (2:ℕ)%4 = 2 by decide, show (2:ℕ)/4 = 0 by decide] at hh
        rw [hx, hb 0 (by omega)] at hh
        exact sub_right_inj.mp hh
      have e := hu.2
      rw [hx, hm, ha] at e
      simpa [h1] using (add_left_cancel (e.trans hv.2.symm))
    have he : (4*j-3)%4 = 1 := by omega
    have hh := h (4*j-3) (by omega) (by omega)
    simpa [Frame.line, show 4*j-3 ≠ 1 by omega, he,
      show (4*j-3)/4+1 = j by omega] using hh
  refine ⟨?_,hb,?_,hd⟩
  · intro j hj
    by_cases hz : j = 0
    · simp [hz, hu.1.1, hv.1.1]
    have hh := h (4*j-2) (by omega) (by omega)
    simp only [Frame.line, show 4*j-2 ≠ 1 by omega, ↓reduceIte,
      show (4*j-2)%4 = 2 by omega, show (4*j-2)/4+1 = j by omega] at hh
    rw [hx, hb _ (by omega)] at hh
    exact sub_right_inj.mp hh
  · intro j hj
    by_cases h0 : j = 0
    · simp [h0, hu.1.2.1, hv.1.2.1]
    by_cases h1 : j = 1
    · simpa [h1, Frame.x] using hx
    have hh := h (4*j-5) (by omega) (by omega)
    simp only [Frame.line, show 4*j-5 ≠ 1 by omega, ↓reduceIte,
      show (4*j-5)%4 = 3 by omega, show (4*j-5)/4+2 = j by omega] at hh
    rw [hx, hd _ (by omega)] at hh
    exact sub_right_inj.mp hh

private theorem jet_read {k : ℕ} (hk : 2 ≤ k) {u v : Frame F} (h : FlagJet k u v) :
    Agree k u.point v.point ∧ Agree k u.line v.line := by
  have hm : u.m = v.m := h.2.1 0 (by omega)
  have hx : u.x = v.x := h.2.2.1 1 (by omega)
  constructor <;> intro i hi hik
  all_goals
    by_cases h1 : i = 1
    · simpa [h1] using (by assumption)
    have hr' : i % 4 < 4 := Nat.mod_lt _ (by decide)
    simp only [Frame.point, Frame.line, h1, ↓reduceIte]
    interval_cases hh : i % 4 <;> simp only
  · rw [hm,h.1 _ (by omega),h.2.1 _ (by omega)]
  · rw [hm,h.2.2.1 _ (by omega),h.2.2.2 _ (by omega)]
  · exact h.1 _ (by omega)
  · exact h.2.2.1 _ (by omega)
  · exact h.2.1 _ (by omega)
  · exact h.2.2.2 _ (by omega)
  · rw [hx,h.2.1 _ (by omega),h.1 _ (by omega)]
  · rw [hx,h.2.2.2 _ (by omega),h.2.2.1 _ (by omega)]

private theorem point_product {k : ℕ} (hk : 2 ≤ k) {u v w : Frame F}
    (hu : u.balanced) (hv : v.balanced) (hw : w.balanced)
    (h : Agree k u.point v.point) :
    Agree k (w.product u).point (w.product v).point := by
  let u' := u.upper (-u.m)
  let v' := v.upper (-v.m)
  have hu' := u.upper_balanced hu (-u.m)
  have hv' := v.upper_balanced hv (-v.m)
  have hj : FlagJet k u' v' := point_jet hk hu' hv'
    (by simp [u',v',Frame.upper_m u hu.1,Frame.upper_m v hv.1])
    (by simpa only [u',v',Frame.point_upper _ hu,Frame.point_upper _ hv] using h)
  have hh := (jet_read hk (jet_product hw.1 hj)).1
  simpa only [u',v',Frame.product_upper,
    Frame.point_upper _ (product_balanced hw hu),
    Frame.point_upper _ (product_balanced hw hv)] using hh

private theorem line_product {k : ℕ} (hk : 2 ≤ k) {u v w : Frame F}
    (hu : u.balanced) (hv : v.balanced) (hw : w.balanced)
    (h : Agree k u.line v.line) :
    Agree k (w.product u).line (w.product v).line := by
  let u' := u.lower (-u.x)
  let v' := v.lower (-v.x)
  have hu' := u.lower_balanced hu (-u.x)
  have hv' := v.lower_balanced hv (-v.x)
  have hj : FlagJet k u' v' := line_jet hk hu' hv'
    (by simp [u',v',Frame.lower_x u hu.1,Frame.lower_x v hv.1])
    (by simpa only [u',v',Frame.line_lower _ hu,Frame.line_lower _ hv] using h)
  have hh := (jet_read hk (jet_product hw.1 hj)).2
  simpa only [u',v',Frame.product_lower,
    Frame.line_lower _ (product_balanced hw hu),
    Frame.line_lower _ (product_balanced hw hv)] using hh

private theorem inverse_exists {w : Frame F} (hw : w.balanced) :
    ∃ z : Frame F, z.balanced ∧ z.product w = identityFrame F ∧
      w.product z = identityFrame F := by
  have h0 : constantCoeff w.det = 1 := by
    have ha := hw.1.1
    have hc := hw.1.2.1
    have hd := hw.1.2.2
    simp only [coeff_zero_eq_constantCoeff] at ha hc hd
    simp [Frame.det,ha,hc,hd]
  let q := invOfUnit w.det (1 : Fˣ)
  have hq : q * w.det = 1 := invOfUnit_mul w.det 1 (by simpa using h0)
  have q0 : constantCoeff q = 1 := by
    have e := congrArg constantCoeff hq
    simpa [h0] using e
  have q1 : coeff 1 q = 0 := by
    have e := congrArg (coeff 1) hq
    simpa [coeff_one_mul,(Frame.balanced_iff hw.1).mp hw,h0] using e
  let z : Frame F := ⟨q*w.d,-(q*w.b),-(q*w.c),q*w.a⟩
  have hz : z.valid := by
    rcases hw.1 with ⟨ha,hc,hd⟩
    simp only [coeff_zero_eq_constantCoeff] at ha hc hd
    simp [z,Frame.valid,q0,ha,hc,hd]
  have hz' : z.balanced := by
    apply (Frame.balanced_iff hz).mpr
    have e : z.det = q*q*w.det := by simp only [z,Frame.det]; ring
    rw [e,coeff_one_mul,coeff_one_mul,q1,(Frame.balanced_iff hw.1).mp hw]
    ring
  have left : z.product w = identityFrame F := by
    ext1 <;> simp only [z,Frame.product,identityFrame]
    · calc
        q*w.d*w.a + -(q*w.b)*w.c = q*w.det := by simp only [Frame.det]; ring
        _ = 1 := hq
    · ring
    · ring
    · calc
        -(q*w.c)*w.b + q*w.a*w.d = q*w.det := by simp only [Frame.det]; ring
        _ = 1 := hq
  have right : w.product z = identityFrame F := by
    ext1 <;> simp only [z,Frame.product,identityFrame]
    · calc
        w.a*(q*w.d) + w.b*-(q*w.c) = q*w.det := by simp only [Frame.det]; ring
        _ = 1 := hq
    · ring
    · ring
    · calc
        w.c*-(q*w.b) + w.d*(q*w.a) = q*w.det := by simp only [Frame.det]; ring
        _ = 1 := hq
  exact ⟨z,hz',left,right⟩

private theorem product_assoc (a b c : Frame F) :
    a.product (b.product c) = (a.product b).product c := by
  ext1 <;> simp only [Frame.product] <;> ring

private theorem identity_product (a : Frame F) :
    (identityFrame F).product a = a := by
  ext1 <;> simp [Frame.product,identityFrame]

private theorem representative (k : ℕ) (p : Bool) (v : Fin k → F) :
    ∃ a : Frame F, a.balanced ∧ a.endpt k p = (if p then .inl v else .inr v) := by
  cases p
  · obtain ⟨a,ha,hp,hl⟩ := Frame.represent (neighborPoint_incident k (extend v) 0)
    exact ⟨a,ha,congrArg Sum.inr ((restrict_congr hl).trans (restrict_extend v))⟩
  · obtain ⟨a,ha,hp,hl⟩ := Frame.represent (neighborLine_incident k (extend v) 0)
    exact ⟨a,ha,congrArg Sum.inl ((restrict_congr hp).trans (restrict_extend v))⟩

private def chosen (k : ℕ) (p : Bool) (v : Fin k → F) : Frame F :=
  Classical.choose (representative k p v)

private theorem chosen_spec (k : ℕ) (p : Bool) (v : Fin k → F) :
    (chosen k p v).balanced ∧ (chosen k p v).endpt k p =
      (if p then .inl v else .inr v) := Classical.choose_spec (representative k p v)

private def act (k : ℕ) (a : Frame F) : Vertex F k → Vertex F k
  | .inl v => (a.product (chosen _ true v)).endpt _ true
  | .inr v => (a.product (chosen _ false v)).endpt _ false

private theorem act_endpt {k : ℕ} (hk : 2 ≤ k) {a b : Frame F}
    (ha : a.balanced) (hb : b.balanced) (p : Bool) :
    act k a (b.endpt k p) = (a.product b).endpt k p := by
  cases p
  · have hs := chosen_spec k false (restrict k b.line)
    have he : Agree k (chosen k false (restrict k b.line)).line b.line :=
      agree_of_restrict (Sum.inr.inj hs.2)
    exact congrArg Sum.inr (restrict_congr (line_product hk hs.1 hb ha he))
  · have hs := chosen_spec k true (restrict k b.point)
    have he : Agree k (chosen k true (restrict k b.point)).point b.point :=
      agree_of_restrict (Sum.inl.inj hs.2)
    exact congrArg Sum.inl (restrict_congr (point_product hk hs.1 hb ha he))

private theorem act_adj {k : ℕ} (hk : 2 ≤ k) {a : Frame F} (ha : a.balanced)
    {v w : Vertex F k} (h : (graph F k).Adj v w) :
    (graph F k).Adj (act k a v) (act k a w) := by
  have core : ∀ (v w : Fin k → F),
      (graph F k).Adj (.inl v) (.inr w) →
      (graph F k).Adj (act k a (.inl v)) (act k a (.inr w)) := by
    intro v w h
    obtain ⟨b,hb,hp,hl⟩ := Frame.represent h
    have ep : b.endpt k true = .inl v :=
      congrArg Sum.inl ((restrict_congr hp).trans (restrict_extend v))
    have el : b.endpt k false = .inr w :=
      congrArg Sum.inr ((restrict_congr hl).trans (restrict_extend w))
    rw [← ep, ← el,act_endpt hk ha hb,act_endpt hk ha hb]
    exact (incident_congr (extend_restrict (a.product b).point)
      (extend_restrict (a.product b).line)).mpr
      ((a.product b).incident (product_balanced ha hb) _)
  cases v with
  | inl v => cases w with
    | inl w => exact False.elim h
    | inr w => exact core v w h
  | inr v => cases w with
    | inl w => exact (core w v h).symm
    | inr w => exact False.elim h

private theorem act_cancel {k : ℕ} (hk : 2 ≤ k) {a b : Frame F}
    (ha : a.balanced) (hb : b.balanced) (hab : a.product b = identityFrame F)
    (v : Vertex F k) : act k a (act k b v) = v := by
  cases v with
  | inl v =>
    change act k a ((b.product (chosen _ true v)).endpt _ true) = _
    rw [act_endpt hk ha (product_balanced hb (chosen_spec _ true v).1),
      product_assoc,hab,identity_product]
    exact (chosen_spec _ true v).2
  | inr v =>
    change act k a ((b.product (chosen _ false v)).endpt _ false) = _
    rw [act_endpt hk ha (product_balanced hb (chosen_spec _ false v).1),
      product_assoc,hab,identity_product]
    exact (chosen_spec _ false v).2

private def actionIso {k : ℕ} (hk : 2 ≤ k) {a : Frame F} (ha : a.balanced) :
    graph F k ≃g graph F k := by
  let b := Classical.choose (inverse_exists ha)
  have hs := Classical.choose_spec (inverse_exists ha)
  have hb : b.balanced := hs.1
  have hba : b.product a = identityFrame F := hs.2.1
  have hab : a.product b = identityFrame F := hs.2.2
  refine { toEquiv :=
    { toFun := act k a
      invFun := act k b
      left_inv := act_cancel hk hb ha hba
      right_inv := act_cancel hk ha hb hab }
           map_rel_iff' := ?_ }
  intro v w
  constructor
  · intro h
    have hh := act_adj hk hb h
    change (graph F k).Adj (act k b (act k a v)) (act k b (act k a w)) at hh
    simpa only [act_cancel hk hb ha hba] using hh
  · exact act_adj hk ha

private theorem product_x {a b : Frame F} (ha : a.valid) (hb : b.valid) :
    (a.product b).x = b.x + a.x := by
  rcases ha with ⟨ha,hc,hd⟩
  rcases hb with ⟨ha',hc',hd'⟩
  simp only [coeff_zero_eq_constantCoeff] at ha hc hd ha' hc' hd'
  simp [Frame.product,Frame.x,coeff_one_mul,hc,hd,ha',hc',add_comm]

private theorem product_m {a b : Frame F} (ha : a.valid) (hb : b.valid) :
    (a.product b).m = b.m + a.m := by
  rcases ha with ⟨ha,hc,hd⟩
  rcases hb with ⟨ha',hc',hd'⟩
  simp only [coeff_zero_eq_constantCoeff] at ha hc hd ha' hc' hd'
  simp [Frame.product,Frame.m,ha,hd']

theorem move_flag_labels_all {k : ℕ} (hk : 2 ≤ k) (v w : Fin k → F)
    (h : (graph F k).Adj (.inl v) (.inr w)) :
    ∃ f : graph F k ≃g graph F k,
      f (root F k true) = .inl v ∧
      f (root F k false) = .inr w ∧
      (∀ p, ∃ q, f (.inl p) = .inl q ∧ extend q 1 = extend p 1 + extend v 1) ∧
      (∀ l, ∃ m, f (.inr l) = .inr m ∧ extend m 1 = extend l 1 + extend w 1) := by
  obtain ⟨a,ha,hp,hl⟩ := Frame.represent h
  have hx : a.x = extend v 1 := by simpa using hp 1 (by omega) (by omega)
  have hm : a.m = extend w 1 := by simpa using hl 1 (by omega) (by omega)
  refine ⟨actionIso hk ha,?_,?_,?_,?_⟩
  · change act k a ((identityFrame F).endpt k true) = _
    rw [act_endpt hk ha (by simp [Frame.balanced,Frame.valid,identityFrame,Frame.x,Frame.m]),
      Frame.product_identity]
    exact congrArg Sum.inl ((restrict_congr hp).trans (restrict_extend v))
  · change act k a ((identityFrame F).endpt k false) = _
    rw [act_endpt hk ha (by simp [Frame.balanced,Frame.valid,identityFrame,Frame.x,Frame.m]),
      Frame.product_identity]
    exact congrArg Sum.inr ((restrict_congr hl).trans (restrict_extend w))
  · intro p
    let b := chosen k true p
    have hb := chosen_spec k true p
    have hb' : b.x = extend p 1 := by
      have he : restrict k b.point = p := Sum.inl.inj hb.2
      have hh := extend_restrict (k := k) b.point 1 (by omega) (by omega)
      rw [he] at hh
      exact hh.symm
    refine ⟨restrict k (a.product b).point,rfl,?_⟩
    calc
      extend (restrict k (a.product b).point) 1 = (a.product b).x :=
        extend_restrict _ 1 (by omega) (by omega)
      _ = extend p 1 + extend v 1 := by rw [product_x ha.1 hb.1.1,hb',hx]
  · intro l
    let b := chosen k false l
    have hb := chosen_spec k false l
    have hb' : b.m = extend l 1 := by
      have he : restrict k b.line = l := Sum.inr.inj hb.2
      have hh := extend_restrict (k := k) b.line 1 (by omega) (by omega)
      rw [he] at hh
      exact hh.symm
    refine ⟨restrict k (a.product b).line,rfl,?_⟩
    calc
      extend (restrict k (a.product b).line) 1 = (a.product b).m :=
        extend_restrict _ 1 (by omega) (by omega)
      _ = extend l 1 + extend w 1 := by rw [product_m ha.1 hb.1.1,hb',hm]

theorem move_flag_all {k : ℕ} (hk : 2 ≤ k) (v w : Fin k → F)
    (h : (graph F k).Adj (.inl v) (.inr w)) :
    ∃ f : graph F k ≃g graph F k,
      f (root F k true) = .inl v ∧ f (root F k false) = .inr w := by
  obtain ⟨f,hp,hl,_⟩ := move_flag_labels_all hk v w h
  exact ⟨f,hp,hl⟩

theorem flag_jet {k : ℕ} (hk : 2 ≤ k) {u v : Frame F}
    (hu : u.balanced) (hv : v.balanced) :
    EqualFlag k u v ↔ FlagJet k u v := by
  constructor
  · intro h
    have hp := agree_of_restrict (Sum.inl.inj (h true))
    have hl := agree_of_restrict (Sum.inr.inj (h false))
    have hm : u.m = v.m := by simpa using hl 1 (by omega) (by omega)
    exact point_jet hk hu hv hm hp
  · intro h p
    have hh := jet_read hk h
    cases p
    · exact congrArg Sum.inr (restrict_congr hh.2)
    · exact congrArg Sum.inl (restrict_congr hh.1)

theorem move_flag_labels {r : ℕ} (hr : 3 ≤ r) (v w : Fin (4*r-5) → F)
    (h : (graph F (4*r-5)).Adj (.inl v) (.inr w)) :
    ∃ f : graph F (4*r-5) ≃g graph F (4*r-5),
      f (root F (4*r-5) true) = .inl v ∧
      f (root F (4*r-5) false) = .inr w ∧
      (∀ p, ∃ q, f (.inl p) = .inl q ∧ extend q 1 = extend p 1 + extend v 1) ∧
      (∀ l, ∃ m, f (.inr l) = .inr m ∧ extend m 1 = extend l 1 + extend w 1) :=
  move_flag_labels_all (by omega) v w h

theorem move_flag {r : ℕ} (hr : 3 ≤ r) (v w : Fin (4*r-5) → F)
    (h : (graph F (4*r-5)).Adj (.inl v) (.inr w)) :
    ∃ f : graph F (4*r-5) ≃g graph F (4*r-5),
      f (root F (4*r-5) true) = .inl v ∧ f (root F (4*r-5) false) = .inr w :=
  move_flag_all (by omega) v w h

theorem flag_seen {r : ℕ} (hr : 3 ≤ r) {u v : Frame F}
    (hu : u.balanced) (hv : v.balanced) :
    (∀ p, u.endpt (4*r-5) p = v.endpt (4*r-5) p) ↔ Seen r true u v := by
  rw [show (∀ p, u.endpt (4*r-5) p = v.endpt (4*r-5) p) ↔ EqualFlag (4*r-5) u v from Iff.rfl,
    flag_jet (by omega) hu hv]
  simp only [FlagJet,Seen, ↓reduceIte]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨fun j hj => ha j (by omega),fun j hj => hb j (by omega),
      fun j hj => hc j (by omega),fun j hj => hd j (by omega)⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨fun j hj => ha j (by omega),fun j hj => hb j (by omega),
      fun j hj => hc j (by omega),fun j hj => hd j (by omega)⟩

end Fan
