import Fan.Fold

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

def UniformTail (r : ℕ) (l : List F) (d : F) : Prop :=
  Good r l ∧ ∀ s : F, Seen r true (pin s l) (pin 0 l) ∧ (beam s l).m = s+d

private def scale (w : Frame F) (u : F) : Frame F :=
  ⟨w.a, C u⁻¹*w.b, C u*w.c, w.d⟩

private def letters (u : F) (p : Bool) : List F → List F
  | [] => []
  | a::l => (if p then u⁻¹*a else u*a)::letters u (!p) l

private theorem scale_step (u : F) (hu : u ≠ 0) (w : Frame F) (p : Bool) (a : F) :
    scale (w.step p a) u = (scale w u).step p (if p then u⁻¹*a else u*a) := by
  have h : (C u : PowerSeries F)*C u⁻¹=1 := by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  cases p <;> ext1 <;> simp only [Frame.step, Bool.false_eq_true, ↓reduceIte, scale, Frame.lower,
    Frame.upper, map_mul] <;> try ring1
  · linear_combination -(X*C a*w.b)*h
  · linear_combination -(C a*w.c)*h

private theorem scale_word (u : F) (hu : u ≠ 0) (w : Frame F) (p : Bool) (l : List F) :
    scale (w.word p l) u = (scale w u).word p (letters u p l) := by
  induction l generalizing w p with
  | nil => rfl
  | cons a l ih => simp only [Frame.word, letters, ih, scale_step u hu]

private theorem letters_length (u : F) (p : Bool) (l : List F) :
    (letters u p l).length=l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [letters, ih]

private theorem letters_good (u : F) (hu : u ≠ 0) (p : Bool) {r : ℕ} {l : List F}
    (hl : Good r l) : Good r (letters u p l) := by
  refine ⟨(letters_length u p l).trans hl.1, ?_⟩
  have h : ∀ a ∈ letters u p l, a ≠ 0 := by
    have hn := hl.2
    clear hl
    induction l generalizing p with
    | nil => simp [letters]
    | cons a l ih =>
      intro b hb
      simp only [letters, List.mem_cons] at hb
      rcases hb with rfl | hb
      · split_ifs
        · exact mul_ne_zero (inv_ne_zero hu) (hn a (by simp))
        · exact mul_ne_zero hu (hn a (by simp))
      · exact ih (!p) (fun a ha => hn a (by simp [ha])) b hb
  exact h

private theorem scaled_word (u : F) (hu : u ≠ 0) (l : List F) :
    (identityFrame F).word false (letters u false l) =
      scale ((identityFrame F).word false l) u := by
  rw [scale_word u hu]
  congr 1
  simp [scale, identityFrame]

private theorem scaled_uniform [CharP F 2] (u : F) (hu : u ≠ 0) {r : ℕ} {l : List F}
    (hl : Good r l) (hc : ((identityFrame F).word false l).c=X^r)
    (ha : ((identityFrame F).word false l).a=((identityFrame F).word false l).d) :
    UniformTail r (letters u false l) (u⁻¹*((identityFrame F).word false l).m) := by
  have hlow (j : ℕ) (hj : j < r) :
      coeff j ((identityFrame F).word false (letters u false l)).c=0 := by
    rw [scaled_word u hu]
    simp [scale, hc, coeff_X_pow, show j ≠ r by omega]
  have hdiag (j : ℕ) (_hj : j < r-1) :
      coeff j (((identityFrame F).word false (letters u false l)).a+
        ((identityFrame F).word false (letters u false l)).d)=0 := by
    rw [scaled_word u hu]
    simp only [scale, ha, map_add]
    exact CharTwo.add_self_eq_zero _
  refine ⟨letters_good u hu false hl, ?_⟩
  intro s
  obtain ⟨hs, hm⟩ := tail_pin_invariant hlow hdiag s
  refine ⟨hs, ?_⟩
  rw [hm, scaled_word u hu]
  simp [scale, Frame.m]

variable [CharP F 2] [Fintype F]

theorem prescribed_head (hq : 4 ≤ Fintype.card F) {r : ℕ} (hr : 4 ≤ r)
    (ho : r%2=0) (b : F) (hb : b ≠ 0) :
    ∃ l d, UniformTail r (b::l) d := by
  obtain ⟨l, hl, hc, ha, _⟩ := even_tail hq hr ho
  cases l with
  | nil => simp [Good] at hl; omega
  | cons a l =>
    have ha0 : a ≠ 0 := hl.2 a (by simp)
    have hu : b/a ≠ 0 := div_ne_zero hb ha0
    have h := scaled_uniform (b/a) hu hl hc ha
    have he : b/a*a=b := div_mul_cancel₀ b ha0
    simpa only [letters, Bool.false_eq_true, ↓reduceIte, Bool.not_false, he] using
      (show ∃ l d, UniformTail r ((b/a*a)::l) d from ⟨letters (b/a) true l, _, h⟩)

theorem prescribed_shift (hq : 4 ≤ Fintype.card F) {r : ℕ} (hr : 4 ≤ r)
    (ho : r%2=0) (b : F) (hb : b ≠ 0) :
    ∃ l, UniformTail r l b := by
  obtain ⟨l, hl, hc, ha, hm⟩ := even_tail hq hr ho
  have h := scaled_uniform b⁻¹ (inv_ne_zero hb) hl hc ha
  rw [hm, inv_inv, mul_one] at h
  exact ⟨_, h⟩

end Fan
