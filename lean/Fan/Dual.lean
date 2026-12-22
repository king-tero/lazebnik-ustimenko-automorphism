import Fan.Basic

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

def Mirror (w v : Frame F) : Prop :=
  v.a = w.d ∧ v.d = w.a ∧ v.c = X*w.b ∧ w.c = X*v.b

theorem mirror_step {w v : Frame F} (h : Mirror w v) (p : Bool) (s : F) :
    Mirror (w.step p s) (v.step (!p) s) := by
  rcases h with ⟨ha,hd,hc,hb⟩
  cases p <;> simp [Mirror, Frame.step, Frame.upper, Frame.lower, ha, hd, hc, hb] <;> ring_nf <;> simp

private theorem mirror_word {w v : Frame F} (h : Mirror w v) (p : Bool) (l : List F) :
    Mirror (w.word p l) (v.word (!p) l) := by
  induction l generalizing w v p with
  | nil => exact h
  | cons s l ih => exact ih (mirror_step h p s) (!p)

private theorem mirror_beam (s : F) (l : List F) :
    Mirror (beam s l) ((identityFrame F).word false (s::l)) := by
  exact mirror_word (by simp [Mirror, identityFrame]) true _

private def read (p : Bool) (E : Frame F) (i : ℕ) : F :=
  if i = 1 then E.x else
  if p then match i % 4 with
    | 0 => -coeff (i/4) E.b
    | 1 => -coeff (i/4+1) E.d
    | 2 => coeff (i/4+1) E.a
    | _ => coeff (i/4+2) E.c
  else match i % 4 with
    | 0 => coeff (i/4+1) E.c
    | 1 => coeff (i/4+1) E.a
    | 2 => -coeff (i/4+1) E.d
    | _ => -coeff (i/4+1) E.b

private theorem beam_balanced (s : F) (l : List F) : (beam s l).balanced := by
  exact Frame.word_balanced (by simp [Frame.balanced, Frame.valid, identityFrame, Frame.x, Frame.m]) _ _

private theorem pin_balanced (s : F) (l : List F) : (pin s l).balanced :=
  Frame.upper_balanced _ (beam_balanced s l) _

private theorem pin_m (s : F) (l : List F) : (pin s l).m = 0 := by
  simp [pin, Frame.upper_m _ (beam_balanced s l).1]

private theorem word_read (p : Bool) (s : F) (l : List F) (i : ℕ) :
    (if p then ((identityFrame F).word p (s::l)).point i
     else ((identityFrame F).word p (s::l)).line i) = read p (pin s l) i := by
  have h := mirror_beam s l
  rcases h with ⟨ha,hd,hc,hb⟩
  have hx : ((identityFrame F).word false (s::l)).x = (beam s l).m := by
    simp only [Frame.x, hc, coeff_succ_X_mul, Frame.m]
  have hm : ((identityFrame F).word false (s::l)).m = (beam s l).x := by
    have hh := congrArg (coeff 1) hb
    simpa only [coeff_succ_X_mul, Frame.x, Frame.m] using hh.symm
  cases p
  · by_cases hi : i = 1
    · simp [hi, read, hm, pin, Frame.upper_x]
    have hh : i%4 < 4 := Nat.mod_lt _ (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte, Frame.line, hi, read]
    interval_cases he : i%4 <;> simp only
    · have hh := congrArg (coeff (i/4+1)) hb
      simpa only [coeff_succ_X_mul, pin, Frame.upper] using hh.symm
    · simp only [hd, pin, Frame.upper]
    · have hh := congrArg (coeff (i/4+1)) hb
      simp only [coeff_succ_X_mul] at hh
      rw [ha, hx, ← hh]
      simp only [pin, Frame.upper, map_add, coeff_C_mul, neg_mul]
      ring
    · rw [hd, hx, hc, show i/4+2 = (i/4+1)+1 by omega, coeff_succ_X_mul]
      simp only [pin, Frame.upper, map_add, coeff_C_mul, neg_mul]
      ring
  · have hp := Frame.point_upper (beam s l) (beam_balanced s l) (-(beam s l).m)
    change (beam s l).point i = _
    rw [← hp]
    change (pin s l).point i = _
    by_cases hi : i = 1
    · simp [hi, read]
    simp only [Frame.point, hi, ↓reduceIte, read, pin_m, zero_mul, zero_sub]
    rfl

theorem lastLabel_beam (p : Bool) (s : F) (l : List F) :
    lastLabel p s l = (beam s l).m := by
  cases p
  · have h := (mirror_beam s l).2.2.1
    simp only [lastLabel, Bool.false_eq_true, ↓reduceIte, Frame.x, h, coeff_succ_X_mul, Frame.m]
  · rfl

private theorem read_iff {r : ℕ} (hr : 3 ≤ r) (p : Bool) {E D : Frame F}
    (he : E.balanced) (hd : D.balanced) (em : E.m = 0) (dm : D.m = 0) :
    Agree (4*r-5) (read p E) (read p D) ↔ Seen r p E D := by
  constructor
  · intro h
    have hx : E.x = D.x := by simpa [read] using h 1 (by omega) (by omega)
    have ca : coeff 0 E.a = coeff 0 D.a := he.1.1.trans hd.1.1.symm
    have cc : coeff 0 E.c = coeff 0 D.c := he.1.2.1.trans hd.1.2.1.symm
    have cd : coeff 0 E.d = coeff 0 D.d := he.1.2.2.trans hd.1.2.2.symm
    have cb : coeff 0 E.b = coeff 0 D.b := em.trans dm.symm
    cases p
    · have dd : coeff 1 E.d = coeff 1 D.d := by
        simpa [read] using h 2 (by omega) (by omega)
      have da : coeff 1 E.a = coeff 1 D.a := by
        have h1 := he.2
        have h2 := hd.2
        rw [em, mul_zero] at h1
        rw [dm, mul_zero] at h2
        linear_combination h1 - h2 - dd
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hz : j = 0
        · simpa [hz] using ca
        by_cases ho : j = 1
        · simpa [ho] using da
        have hh := h (4*j-3) (by omega) (by omega)
        simpa [read, show 4*j-3 ≠ 1 by omega, show (4*j-3)%4=1 by omega,
          show (4*j-3)/4+1=j by omega] using hh
      · intro j hj
        simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
        by_cases hz : j = 0
        · simpa [hz] using cb
        have hh := h (4*j-1) (by omega) (by omega)
        simpa [read, show 4*j-1 ≠ 1 by omega, show (4*j-1)%4=3 by omega,
          show (4*j-1)/4+1=j by omega] using hh
      · intro j hj
        simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
        by_cases hz : j = 0
        · simpa [hz] using cc
        by_cases ho : j = 1
        · simpa [ho, Frame.x] using hx
        have hh := h (4*j-4) (by omega) (by omega)
        simpa [read, show 4*j-4 ≠ 1 by omega, show (4*j-4)%4=0 by omega,
          show (4*j-4)/4+1=j by omega] using hh
      · intro j hj
        by_cases hz : j = 0
        · simpa [hz] using cd
        have hh := h (4*j-2) (by omega) (by omega)
        simpa [read, show 4*j-2 ≠ 1 by omega, show (4*j-2)%4=2 by omega,
          show (4*j-2)/4+1=j by omega] using hh
    · have da : coeff 1 E.a = coeff 1 D.a := by
        simpa [read] using h 2 (by omega) (by omega)
      have dd : coeff 1 E.d = coeff 1 D.d := by
        have h1 := he.2
        have h2 := hd.2
        rw [em, mul_zero] at h1
        rw [dm, mul_zero] at h2
        linear_combination h1 - h2 - da
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hz : j = 0
        · simpa [hz] using ca
        have hh := h (4*j-2) (by omega) (by omega)
        simpa [read, show 4*j-2 ≠ 1 by omega, show (4*j-2)%4=2 by omega,
          show (4*j-2)/4+1=j by omega] using hh
      · intro j hj
        simp only [↓reduceIte] at hj ⊢
        by_cases hz : j = 0
        · simpa [hz] using cb
        have hh := h (4*j) (by omega) (by omega)
        simpa [read, show 4*j ≠ 1 by omega] using hh
      · intro j hj
        simp only [↓reduceIte] at hj ⊢
        by_cases hz : j = 0
        · simpa [hz] using cc
        by_cases ho : j = 1
        · simpa [ho, Frame.x] using hx
        have hh := h (4*j-5) (by omega) (by omega)
        simpa [read, show 4*j-5 ≠ 1 by omega, show (4*j-5)%4=3 by omega,
          show (4*j-5)/4+2=j by omega] using hh
      · intro j hj
        by_cases hz : j = 0
        · simpa [hz] using cd
        by_cases ho : j = 1
        · simpa [ho] using dd
        have hh := h (4*j-3) (by omega) (by omega)
        simpa [read, show 4*j-3 ≠ 1 by omega, show (4*j-3)%4=1 by omega,
          show (4*j-3)/4+1=j by omega] using hh
  · rintro ⟨ha,hb,hc,hd⟩ i hi hik
    have hx : E.x = D.x := hc 1 (by cases p <;> simp_all <;> omega)
    by_cases h1 : i = 1
    · simpa [h1, read] using hx
    have hm : i%4 < 4 := Nat.mod_lt _ (by decide)
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb hc ⊢
    all_goals simp only [read, h1, ↓reduceIte]
    all_goals interval_cases hh : i%4 <;> simp only
    · exact hc _ (by omega)
    · exact ha _ (by omega)
    · exact congrArg Neg.neg (hd _ (by omega))
    · exact congrArg Neg.neg (hb _ (by omega))
    · exact congrArg Neg.neg (hb _ (by omega))
    · exact congrArg Neg.neg (hd _ (by omega))
    · exact ha _ (by omega)
    · exact hc _ (by omega)

theorem finish_iff {r : ℕ} (hr : 3 ≤ r) (p : Bool) (s t : F) (l h : List F) :
    finish (4*r-5) p s l = finish (4*r-5) p t h ↔
      Seen r p (pin s l) (pin t h) := by
  have he : finish (4*r-5) p s l = finish (4*r-5) p t h ↔
      Agree (4*r-5) (read p (pin s l)) (read p (pin t h)) := by
    have wh (u : F) (v : List F) :
        (if p then ((identityFrame F).word p (u::v)).point
         else ((identityFrame F).word p (u::v)).line) = read p (pin u v) := by
      funext i
      cases p
      · simpa using word_read false u v i
      · simpa using word_read true u v i
    cases p <;> simp only [finish, Frame.endpt, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq]
    all_goals
      constructor
      · intro hh
        have hhh := agree_of_restrict hh
        simpa only [← wh, Bool.false_eq_true, ↓reduceIte] using hhh
      · intro hh
        apply restrict_congr
        simpa only [← wh, Bool.false_eq_true, ↓reduceIte] using hh
  exact he.trans (read_iff hr p (pin_balanced s l) (pin_balanced t h) (pin_m s l) (pin_m t h))

theorem seen_trans {r : ℕ} {p : Bool} {A B C : Frame F}
    (h : Seen r p A B) (g : Seen r p B C) : Seen r p A C := by
  exact ⟨fun j hj => (h.1 j hj).trans (g.1 j hj),
    fun j hj => (h.2.1 j hj).trans (g.2.1 j hj),
    fun j hj => (h.2.2.1 j hj).trans (g.2.2.1 j hj),
    fun j hj => (h.2.2.2 j hj).trans (g.2.2.2 j hj)⟩

theorem seen_symm {r : ℕ} {p : Bool} {A B : Frame F}
    (h : Seen r p A B) : Seen r p B A := by
  exact ⟨fun j hj => (h.1 j hj).symm, fun j hj => (h.2.1 j hj).symm,
    fun j hj => (h.2.2.1 j hj).symm, fun j hj => (h.2.2.2 j hj).symm⟩

theorem words_iff {r : ℕ} (hr : 3 ≤ r) (p : Bool) :
    AllWords F r p ↔ AllLabels F r (4*r-5) p := by
  constructor
  · rintro ⟨E, hs, hm⟩
    obtain ⟨l, hl, he⟩ := hs 0
    refine ⟨finish (4*r-5) p 0 l, ?_, ?_⟩
    · intro s
      obtain ⟨h, hh, hh'⟩ := hs s
      exact ⟨h, hh, (finish_iff hr p s 0 h l).mpr (seen_trans hh' (seen_symm he))⟩
    · intro m
      obtain ⟨s,h,hh,hm',hh'⟩ := hm m
      exact ⟨s,h,hh, (lastLabel_beam p s h).trans hm',
        (finish_iff hr p s 0 h l).mpr (seen_trans hh' (seen_symm he))⟩
  · rintro ⟨z,hs,hm⟩
    obtain ⟨l,hl,he⟩ := hs 0
    refine ⟨pin 0 l, ?_, ?_⟩
    · intro s
      obtain ⟨h,hh,hh'⟩ := hs s
      exact ⟨h,hh,(finish_iff hr p s 0 h l).mp (hh'.trans he.symm)⟩
    · intro m
      obtain ⟨s,h,hh,hm',hh'⟩ := hm m
      exact ⟨s,h,hh,(lastLabel_beam p s h).symm.trans hm',
        (finish_iff hr p s 0 h l).mp (hh'.trans he.symm)⟩

end Fan
