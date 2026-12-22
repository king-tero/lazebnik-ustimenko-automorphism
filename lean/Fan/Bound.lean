import Fan.Basic

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

private def TopBound (n : ℕ) (w : Frame F) : Prop :=
  (∀ i, n < 2*i → coeff i w.a = 0) ∧
  (∀ i, n < 2*i+2 → coeff i w.b = 0)

private theorem top_id : TopBound 0 (identityFrame F) := by
  constructor
  · intro i hi
    have : i ≠ 0 := by omega
    simp [identityFrame, this]
  · intro i hi; simp [identityFrame]

private theorem top_step {n : ℕ} {w : Frame F} (h : TopBound n w) (s : F) :
    TopBound (n+1) (w.step (decide (n%2=1)) s) := by
  have hn := Nat.mod_lt n (by omega : 0<2)
  by_cases hp : n%2=1
  · constructor
    · intro i hi
      simpa [Frame.step, hp, Frame.upper] using h.1 i (by omega)
    · intro i hi
      simp [Frame.step, hp, Frame.upper, h.2 i (by omega), h.1 i (by omega)]
  · constructor
    · intro i hi
      have hi0 : i ≠ 0 := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      simp [Frame.step, hp, Frame.lower, h.1 (k+1) (by omega),
        h.2 k (by omega)]
    · intro i hi
      simpa [Frame.step, hp, Frame.lower] using h.2 i (by omega)

private theorem top_word {n : ℕ} {w : Frame F} (h : TopBound n w) (l : List F) :
    TopBound (n+l.length) (w.word (decide (n%2=1)) l) := by
  induction l generalizing n w with
  | nil => simpa [Frame.word] using h
  | cons s l ih =>
    have hb : decide ((n+1)%2=1) = !(decide (n%2=1)) := by
      have := Nat.mod_lt n (by omega : 0<2)
      by_cases he : n%2=1 <;> simp [he] <;> omega
    simpa [Frame.word, hb, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (top_step h s)

private theorem tail_top_bound (l : List F) :
    (∀ i, l.length < 2*i → coeff i ((identityFrame F).word false l).a = 0) ∧
    (∀ i, l.length < 2*i+2 → coeff i ((identityFrame F).word false l).b = 0) := by
  simpa [TopBound] using top_word (F := F) top_id l

private def flip (u : Bool) (n : ℕ) : Bool := if n%2=0 then u else !u

private theorem flip_succ (u : Bool) (n : ℕ) : flip u (n+1) = flip (!u) n := by
  have := Nat.mod_lt n (by omega : 0<2)
  by_cases h : n%2=0 <;> cases u <;> simp [flip, h] <;> omega

private theorem word_append (w : Frame F) (u : Bool) (l r : List F) :
    w.word u (l++r) = (w.word u l).word (flip u l.length) r := by
  induction l generalizing w u with
  | nil => simp [Frame.word, flip]
  | cons s l ih => simp [Frame.word, ih, flip_succ]

omit [Field F] in
private theorem split_last {l : List F} (h : 0 < l.length) :
    ∃ p t, l = p ++ [t] := by
  cases hh : l.reverse with
  | nil => have hz : l.length = 0 := by simpa using congrArg List.length hh
           omega
  | cons t p =>
    refine ⟨p.reverse, t, ?_⟩
    have := congrArg List.reverse hh
    simpa using this

private theorem prod_ne {l : List F} (h : ∀ s ∈ l, s ≠ 0) : l.prod ≠ 0 :=
  List.prod_ne_zero (fun hz => h 0 hz rfl)

private theorem tail_last_facts {r : ℕ} (hr : 2 ≤ r) {l : List F}
    (hl : Good r l) :
    coeff (r-1) ((identityFrame F).word false l).d ≠ 0 ∧
    (coeff (r-1) ((identityFrame F).word false l).c = 0 →
      coeff (r-2) ((identityFrame F).word false l).d ≠ 0) := by
  obtain ⟨p, t, rfl⟩ := split_last (l := l) (by have := hl.1; omega)
  have hp : p.length = 2*(r-1) := by have := hl.1; simp at this; omega
  have hn : ∀ a ∈ p, a ≠ 0 := by
    intro a ha; exact hl.2 a (by simp [ha])
  have he : (identityFrame F).word false (p++[t]) =
      ((identityFrame F).word false p).lower t := by
    rw [word_append]; simp [flip, hp, Frame.word, Frame.step]
  rw [he]
  constructor
  · simpa [Frame.lower, tail_dtop hp] using prod_ne hn
  · intro hc hd
    obtain ⟨q, v, hq⟩ := split_last (l := p) (by omega)
    have hql : q.length+1=2*(r-1) := by rw [hq] at hp; simpa using hp
    have hqn : ∀ a ∈ q, a ≠ 0 := by
      intro a ha; exact hn a (by simp [hq, ha])
    have hep : (identityFrame F).word false p =
        ((identityFrame F).word false q).upper v := by
      rw [hq, word_append]
      have hpar : q.length%2 ≠ 0 := by omega
      simp [flip, hpar, Frame.word, Frame.step]
    have hpc : coeff (r-1) ((identityFrame F).word false p).c ≠ 0 := by
      rw [hep]; simpa [Frame.upper, tail_top hql] using prod_ne hqn
    have hidx : r-1=(r-2)+1 := by omega
    rw [hidx] at hc
    have hd' : coeff (r-2) ((identityFrame F).word false p).d = 0 := hd
    simp [Frame.lower, hd'] at hc
    exact hpc (by simpa [hidx] using hc)

private theorem beam_product (s : F) (l : List F) :
    beam s l = ((identityFrame F).upper s).product ((identityFrame F).word false l) := by
  rw [Frame.product_word, Frame.product_identity]
  rfl

theorem beam_coefficients {r : ℕ} (hr : 3 ≤ r) {s : F} {l : List F}
    (hl : Good r l) :
    (beam s l).valid ∧ (beam s l).det = 1 ∧
    Below (r+1) (beam s l).a ∧ Below r (beam s l).b ∧
    Below (r+1) (beam s l).c ∧ Below r (beam s l).d ∧
    coeff r (beam s l).c ≠ 0 ∧
    coeff r (beam s l).a = s * coeff r (beam s l).c ∧
    coeff (r-1) (beam s l).d ≠ 0 ∧
    coeff (r-1) (beam s l).b = s * coeff (r-1) (beam s l).d ∧
    (coeff (r-1) (beam s l).c = 0 → coeff (r-2) (beam s l).d ≠ 0) := by
  have hv : (beam s l).valid := Frame.word_valid
    (by simp [Frame.valid, identityFrame]) true (s::l)
  have hdet : (beam s l).det = 1 := by
    rw [beam, Frame.word_det]; simp [Frame.det, identityFrame]
  have ht := tail_top_bound l
  have hb := tail_bottom_bound l
  have hlast := tail_last_facts (by omega : 2 ≤ r) hl
  have hlen := hl.1
  have he := beam_product s l
  have hc : coeff r ((identityFrame F).word false l).c ≠ 0 := by
    rw [tail_top (by omega)]; exact prod_ne hl.2
  have ha : (beam s l).a = ((identityFrame F).word false l).a +
      C s * ((identityFrame F).word false l).c := by
    rw [he]; simp [Frame.product, Frame.upper, identityFrame]
  have hb' : (beam s l).b = ((identityFrame F).word false l).b +
      C s * ((identityFrame F).word false l).d := by
    rw [he]; simp [Frame.product, Frame.upper, identityFrame]
  have hc' : (beam s l).c = ((identityFrame F).word false l).c := by
    rw [he]; simp [Frame.product, Frame.upper, identityFrame]
  have hd : (beam s l).d = ((identityFrame F).word false l).d := by
    rw [he]; simp [Frame.product, Frame.upper, identityFrame]
  refine ⟨hv, hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [ha, ht.1 i (by omega), hb.1 i (by omega)]
  · intro i hi
    simp [hb', ht.2 i (by omega), hb.2 i (by omega)]
  · intro i hi
    rw [hc']; exact hb.1 i (by omega)
  · intro i hi
    rw [hd]; exact hb.2 i (by omega)
  · rwa [hc']
  · simp [ha, hc', ht.1 r (by omega)]
  · rw [hd]; exact hlast.1
  · simp [hb', hd, ht.2 (r-1) (by omega)]
  · rw [hc', hd]; exact hlast.2

theorem beam_box {r : ℕ} (hr : 3 ≤ r) {s : F} {l : List F} {E : Frame F}
    (hl : Good r l) (h : Seen r false (pin s l) E) :
    Box r (expand (E.cut r)) ∧
      ∃ u : F, Acts r (expand (E.cut r)) (beam s l) s (beam s l).m u := by
  obtain ⟨hv, hdet, hA, hB, hC, hD, hu, hleadA, hlead, hlink, hnext⟩ :=
    beam_coefficients hr hl
  let T := expand (E.cut r)
  have ea (i : ℕ) : coeff i T.a = if i < r then coeff i (beam s l).a else 0 := by
    by_cases hi : i < r
    · simpa [T, expand, Frame.cut, hi, pin, Frame.upper] using (h.1 i hi).symm
    · simp [T, expand, Frame.cut, hi]
  have ec (i : ℕ) : coeff i T.c = if i < r then coeff i (beam s l).c else 0 := by
    by_cases hi : i < r
    · simpa [T, expand, Frame.cut, hi, pin, Frame.upper] using (h.2.2.1 i hi).symm
    · simp [T, expand, Frame.cut, hi]
  have eb (i : ℕ) : coeff i T.b =
      if i < r then coeff i (beam s l).b - (beam s l).m * coeff i (beam s l).a else 0 := by
    by_cases hi : i < r
    · have hh := (h.2.1 i hi).symm
      simpa [T, expand, Frame.cut, hi, pin, Frame.upper, sub_eq_add_neg] using hh
    · simp [T, expand, Frame.cut, hi]
  have ed (i : ℕ) : coeff i T.d =
      if i < r then coeff i (beam s l).d - (beam s l).m * coeff i (beam s l).c else 0 := by
    by_cases hi : i < r
    · simpa [T, expand, Frame.cut, hi, pin, Frame.upper, sub_eq_add_neg] using
        (h.2.2.2 i hi).symm
    · simp [T, expand, Frame.cut, hi]
  have ba : Below r T.a := by intro i hi; simp [ea, show ¬ i<r by omega]
  have bb : Below r T.b := by intro i hi; simp [eb, show ¬ i<r by omega]
  have bc : Below r T.c := by intro i hi; simp [ec, show ¬ i<r by omega]
  have bd : Below r T.d := by intro i hi; simp [ed, show ¬ i<r by omega]
  have tv : T.valid := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [ea, show 0<r by omega] using hv.1
    · simpa [ec, show 0<r by omega] using hv.2.1
    · simpa [ed, show 0<r by omega, hv.2.1] using hv.2.2
  refine ⟨⟨tv, ba, bb, bc, bd⟩, coeff r (beam s l).c, ?_⟩
  change Acts r T (beam s l) s (beam s l).m (coeff r (beam s l).c)
  refine ⟨hu, hdet, ?_, ?_, ?_, ?_, hlead, hlink, hnext⟩
  · ext i
    simp only [map_add, coeff_C_mul, coeff_X_pow]
    by_cases hi : i < r
    · simp [ea, hi, show i ≠ r by omega]
    · by_cases he : i=r
      · subst i; simp [ea, hleadA]
      · simp [ea, hi, he, hA i (by omega)]
  · ext i
    simp only [map_add, coeff_C_mul]
    by_cases hi : i < r
    · simp [eb, ea, hi]
    · simp [eb, ea, hi, hB i (by omega)]
  · ext i
    simp only [map_add, coeff_C_mul, coeff_X_pow]
    by_cases hi : i < r
    · simp [ec, hi, show i ≠ r by omega]
    · by_cases he : i=r
      · subst i; simp [ec]
      · simp [ec, hi, he, hC i (by omega)]
  · ext i
    simp only [map_add, coeff_C_mul]
    by_cases hi : i < r
    · simp [ed, ec, hi]
    · simp [ed, ec, hi, hD i (by omega)]

end Fan
