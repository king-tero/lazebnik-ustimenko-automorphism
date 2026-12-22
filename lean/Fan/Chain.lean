import Fan.Basic

noncomputable section
namespace Fan
open Ustimenko Ustimenko.Frame PowerSeries SimpleGraph
variable {F : Type*} [Field F] {k r : ℕ} {w : Frame F}

theorem step_fixes (h : w.balanced) (u : Bool) (s : F) (k : ℕ) :
    (w.step u s).endpt k u = w.endpt k u := by
  cases u <;> simp [step,endpt,w.line_lower h,w.point_upper h]

theorem adj_flip (h : w.balanced) (u : Bool) (k : ℕ) :
    (graph F k).Adj (w.endpt k u) (w.endpt k (!u)) := by
  have hi := (incident_congr (extend_restrict (k := k) w.point) (extend_restrict (k := k) w.line)).mpr
    (w.incident h k)
  cases u <;> exact hi

theorem adj_step (h : w.balanced) (u : Bool) (s : F) (k : ℕ) :
    (graph F k).Adj (w.endpt k u) ((w.step u s).endpt k (!u)) :=
  (step_fixes h u s k) ▸ adj_flip (step_balanced h u s) u k

theorem lift_adj (h : w.balanced) (u : Bool) {y : Vertex F k}
    (hy : (graph F k).Adj (w.endpt k u) y) :
    ∃ s, (w.step u s).endpt k (!u) = y := by
  cases u
  · cases y with
    | inr _ => exact False.elim hy
    | inl p =>
      change Incident k (extend p) (extend (restrict k w.line)) at hy
      let s := extend p 1 - w.x
      have hi := (incident_congr (show Agree k (extend p) (extend p) from fun _ _ _ => rfl)
        (extend_restrict (k := k) w.line)).mp hy
      have h' := (w.lower s).incident (w.lower_balanced h s) k
      rw [w.line_lower h] at h'
      have he := incident_point_unique h' hi (by simp [w.lower_x h.1,s])
      exact ⟨s, congrArg Sum.inl ((restrict_congr he).trans (restrict_extend p))⟩
  · cases y with
    | inl _ => exact False.elim hy
    | inr l =>
      change Incident k (extend (restrict k w.point)) (extend l) at hy
      let s := extend l 1 - w.m
      have hi := (incident_congr (extend_restrict (k := k) w.point)
        (show Agree k (extend l) (extend l) from fun _ _ _ => rfl)).mp hy
      have h' := (w.upper s).incident (w.upper_balanced h s) k
      rw [w.point_upper h] at h'
      have he := incident_line_unique h' hi (by simp [w.upper_m h.1,s])
      exact ⟨s, congrArg Sum.inr ((restrict_congr he).trans (restrict_extend l))⟩

def label (v : Vertex F k) : F :=
  match v with
  | .inl v => extend v 1
  | .inr v => extend v 1

theorem label_endpt (hk : 1 ≤ k) (w : Frame F) (u : Bool) :
    label (w.endpt k u) = if u then w.x else w.m := by
  cases u <;> simp [label, Frame.endpt, extend, restrict, hk]

theorem step_ne (hk : 1 ≤ k) (h : w.balanced) (u : Bool) (s : F) :
    w.endpt k (!u) ≠ (w.step u s).endpt k (!u) ↔ s ≠ 0 := by
  constructor
  · intro hn hz
    subst s
    apply hn
    cases u <;> simp [Frame.step, Frame.lower]
  · intro hs he
    have he' := congrArg label he
    rw [label_endpt hk, label_endpt hk] at he'
    cases u <;> simp [Frame.step, w.lower_x h.1, w.upper_m h.1] at he'
    all_goals exact hs (by linear_combination he')

private theorem side_succ (u : Bool) (n : ℕ) : side u (n+1) = side (!u) n := by
  unfold side
  split_ifs <;> first | omega | rfl | simp

theorem route_adj {v x y z : Vertex F k} {n : ℕ}
    (h : Route (graph F k) v x n y z) : (graph F k).Adj v x := by
  cases h with
  | stop h => exact h
  | more h _ _ => exact h

theorem route_words (hk : 1 ≤ k) (h : w.balanced) (u : Bool)
    {n : ℕ} {y z : Vertex F k} :
    Route (graph F k) (w.endpt k (!u)) (w.endpt k u) n y z ↔
    ∃ l : List F, l.length = n ∧ (∀ a ∈ l, a ≠ 0) ∧
      (w.word u l).endpt k (!side u n) = y ∧
      (w.word u l).endpt k (side u n) = z := by
  induction n generalizing w u y z with
  | zero =>
    constructor
    · intro ht
      cases ht
      exact ⟨[], rfl, by simp, rfl, rfl⟩
    · rintro ⟨l, hl, _, hy, hz⟩
      have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst l
      simp only [Frame.word, side, Nat.zero_mod, ite_true] at hy hz
      subst y; subst z
      exact .stop (by simpa using adj_flip h (!u) k)
  | succ n ih =>
    constructor
    · intro ht
      cases ht with
      | more he hn tail =>
        obtain ⟨a, ha⟩ := lift_adj h u (route_adj tail)
        have hn' : a ≠ 0 := (step_ne hk h u a).mp (ha.symm ▸ hn)
        have ht' := tail
        rw [← ha, ← step_fixes h u a k] at ht'
        obtain ⟨l, hl, hn, hy, hz⟩ := (ih (w.step_balanced h u a) (!u)).mp (by simpa using ht')
        exact ⟨a::l, by simp [hl], by simpa using And.intro hn' hn,
          by simpa [Frame.word, side_succ] using hy,
          by simpa [Frame.word, side_succ] using hz⟩
    · rintro ⟨l, hl, hn, hy, hz⟩
      cases l with
      | nil => simp at hl
      | cons a l =>
        have hl' : l.length = n := by simpa using hl
        have ht := (ih (w.step_balanced h u a) (!u)).mpr
          ⟨l, hl', fun b hb => hn b (List.mem_cons_of_mem a hb),
            by simpa [Frame.word, side_succ] using hy,
            by simpa [Frame.word, side_succ] using hz⟩
        rw [Bool.not_not, step_fixes h] at ht
        have hm := Route.more (show (graph F k).Adj (w.endpt k (!u)) (w.endpt k u) by simpa using adj_flip h (!u) k)
          ((step_ne hk h u a).mpr (hn a (List.mem_cons_self))) ht
        simpa [step_fixes h, Bool.not_not] using hm

theorem neighbors_unique (hk : 1 ≤ k) (h : w.balanced) (u : Bool)
    {y z : Vertex F k} (hy : (graph F k).Adj (w.endpt k u) y)
    (hz : (graph F k).Adj (w.endpt k u) z) (he : label y = label z) : y = z := by
  obtain ⟨a, rfl⟩ := lift_adj h u hy
  obtain ⟨b, rfl⟩ := lift_adj h u hz
  rw [label_endpt hk, label_endpt hk] at he
  have hab : a = b := by
    cases u <;> simp [step, w.lower_x h.1, w.upper_m h.1] at he
    all_goals linear_combination he
  rw [hab]

theorem neighbors_label (hk : 1 ≤ k) (h : w.balanced) (u : Bool) (m : F) :
    ∃ y, (graph F k).Adj (w.endpt k u) y ∧ label y = m := by
  refine ⟨(w.step u (m - (if u then w.m else w.x))).endpt k (!u),
    adj_step h u _ k, ?_⟩
  rw [label_endpt hk]
  cases u <;> simp [step, w.lower_x h.1, w.upper_m h.1]

theorem identity_balanced : (identityFrame F).balanced := by
  simp [balanced, valid, identityFrame, Frame.x, Frame.m]

def first (p : Bool) (s : F) : Vertex F k :=
  ((identityFrame F).step p s).endpt k (!p)

theorem first_adj (p : Bool) (s : F) :
    (graph F k).Adj (root F k p) (first p s) := adj_step identity_balanced p s k

theorem from_first (hr : 2 ≤ r) (hk : 1 ≤ k) (p : Bool) (s : F)
    (y z : Vertex F k) :
    Route (graph F k) (root F k p) (first p s) (2*r-1) y z ↔
    ∃ l, Good r l ∧
      (((identityFrame F).word p (s::l)).endpt k (!p)) = y ∧ finish k p s l = z := by
  have hb := step_balanced identity_balanced p s
  have hs : side (!p) (2*r-1) = p := by
    have ho : (2*r-1) % 2 = 1 := by omega
    simp [side, ho]
  have he := route_words hk hb (!p) (n := 2*r-1) (y := y) (z := z)
  simpa [Bool.not_not, step_fixes identity_balanced, root, first, hs,
    Good, Frame.word, finish, and_assoc] using he

theorem last_label (hk : 1 ≤ k) (p : Bool) (s : F) (l : List F) :
    label (((identityFrame F).word p (s::l)).endpt k (!p)) = lastLabel p s l := by
  rw [label_endpt hk]
  cases p <;> rfl

theorem routes_iff (hr : 2 ≤ r) (hk : 1 ≤ k) (p : Bool) :
    HasFan (graph F k) (2*r-1) (root F k p) ↔ AllLabels F r k p := by
  constructor
  · rintro ⟨z, ha, hb⟩
    refine ⟨z, ?_, ?_⟩
    · intro s
      obtain ⟨y, ht⟩ := ha (first p s) (first_adj p s)
      obtain ⟨l, hl, _, hz⟩ := (from_first hr hk p s y z).mp ht
      exact ⟨l, hl, hz⟩
    · intro m
      obtain ⟨y₀, ht₀⟩ := ha (first p 0) (first_adj p 0)
      obtain ⟨l₀, _, _, hz₀⟩ := (from_first hr hk p 0 y₀ z).mp ht₀
      have hw := word_balanced identity_balanced p (0::l₀)
      obtain ⟨y, hy, hm⟩ := neighbors_label hk hw p m
      change (((identityFrame F).word p (0::l₀)).endpt k p) = z at hz₀
      rw [hz₀] at hy
      obtain ⟨v, ht⟩ := hb y hy.symm
      obtain ⟨s, hs⟩ := lift_adj identity_balanced p (route_adj ht)
      change first p s = v at hs
      rw [← hs] at ht
      obtain ⟨l, hl, hey, hz⟩ := (from_first hr hk p s y z).mp ht
      refine ⟨s, l, hl, ?_, hz⟩
      rw [← last_label hk, hey, hm]
  · rintro ⟨z, ha, hb⟩
    refine ⟨z, ?_, ?_⟩
    · intro v hv
      obtain ⟨s, hs⟩ := lift_adj identity_balanced p hv
      change first p s = v at hs
      obtain ⟨l, hl, hz⟩ := ha s
      refine ⟨((identityFrame F).word p (s::l)).endpt k (!p), ?_⟩
      rw [← hs]
      exact (from_first hr hk p s _ z).mpr ⟨l, hl, rfl, hz⟩
    · intro y hy
      obtain ⟨s, l, hl, hm, hz⟩ := hb (label y)
      have hw := word_balanced identity_balanced p (s::l)
      change (((identityFrame F).word p (s::l)).endpt k p) = z at hz
      have hy' : (graph F k).Adj (((identityFrame F).word p (s::l)).endpt k p) y := by
        rw [hz]
        exact hy.symm
      have hey := neighbors_unique hk hw p (adj_flip hw p k) hy'
        ((last_label hk p s l).trans hm)
      refine ⟨first p s, ?_⟩
      exact (from_first hr hk p s y z).mpr ⟨l, hl, hey, hz⟩

theorem first_label (hk : 1 ≤ k) (p : Bool) (s : F) :
    label (first (k := k) p s) = s := by
  unfold first
  rw [label_endpt hk]
  cases p <;> simp [step, identityFrame, Frame.x, Frame.m, lower, upper]

end Fan
