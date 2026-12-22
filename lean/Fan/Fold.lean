import Fan.FoldWord

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F] [CharP F 2]

local instance : CharP (PowerSeries F) 2 := by
  constructor
  intro n
  have hn : (n : PowerSeries F) = C (n : F) := by simp
  rw [hn, ← map_zero C, C_injective.eq_iff]
  exact CharP.cast_eq_zero_iff F 2 n

theorem tail_pin_invariant {r : ℕ} {l : List F}
    (hlow : ∀ j < r, coeff j ((identityFrame F).word false l).c = 0)
    (hdiag : ∀ j < r-1, coeff j (((identityFrame F).word false l).a +
      ((identityFrame F).word false l).d) = 0) :
    ∀ s : F, Seen r true (pin s l) (pin 0 l) ∧
      (beam s l).m = s + ((identityFrame F).word false l).m := by
  let M := (identityFrame F).word false l
  change ∀ j < r, coeff j M.c = 0 at hlow
  change ∀ j < r-1, coeff j (M.a+M.d) = 0 at hdiag
  have hv : M.valid := Frame.word_valid (by simp [Frame.valid, identityFrame]) _ _
  have hb (s : F) : beam s l = (⟨M.a + C s*M.c, M.b + C s*M.d, M.c, M.d⟩ : Frame F) := by
    have h := Frame.product_word ((identityFrame F).upper s) (identityFrame F) false l
    simpa [beam, Frame.word, Frame.step, Frame.product, Frame.upper, identityFrame, M] using h.symm
  have hm (s : F) : (beam s l).m = M.m + s := by
    have hd : constantCoeff M.d = 1 := by simpa only [coeff_zero_eq_constantCoeff] using hv.2.2
    rw [hb]; simp [Frame.m, hd]
  have hp (s : F) : pin s l = (⟨M.a+C s*M.c,
      M.b+C s*M.d+C (-(M.m+s))*(M.a+C s*M.c),
      M.c, M.d+C (-(M.m+s))*M.c⟩ : Frame F) := by
    unfold pin
    rw [hm, hb]; rfl
  have hs (s : F) : Seen r true (pin s l) (pin 0 l) := by
    unfold Seen
    rw [hp, hp]
    simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      simp [hlow j hj]
    · intro j hj
      have h₁ := hlow j (by omega)
      have h₂ := hdiag j hj
      simp only [map_add, coeff_C_mul] at h₂ ⊢
      rw [h₁]
      have hrel : coeff j M.d = coeff j M.a := CharTwo.add_eq_zero.mp h₂ |>.symm
      rw [hrel]
      simp only [mul_zero, add_zero, zero_mul]
      ring
    · intro j hj; trivial
    · intro j hj
      simp only [map_add, coeff_C_mul, hlow j hj, mul_zero, add_zero]
  intro s
  exact ⟨hs s, (hm s).trans (add_comm _ _)⟩

private theorem point_from_tail {r : ℕ} {l : List F}
    (hl : Good r l) (hc : ((identityFrame F).word false l).c = X^r)
    (ha : ((identityFrame F).word false l).a + ((identityFrame F).word false l).d = 0 ∨
      ((identityFrame F).word false l).a + ((identityFrame F).word false l).d = X^(r-1)) :
    AllWords F r true := by
  have hlow (j : ℕ) (hj : j < r) :
      coeff j ((identityFrame F).word false l).c = 0 := by
    rw [hc, coeff_X_pow]; simp [show j ≠ r by omega]
  have hdiag (j : ℕ) (hj : j < r-1) :
      coeff j (((identityFrame F).word false l).a + ((identityFrame F).word false l).d) = 0 := by
    rcases ha with ha | ha
    · rw [ha]; simp
    · rw [ha, coeff_X_pow]; simp [show j ≠ r-1 by omega]
  have hs := tail_pin_invariant hlow hdiag
  refine ⟨pin 0 l, fun s => ⟨l, hl, (hs s).1⟩, ?_⟩
  intro m
  refine ⟨m-((identityFrame F).word false l).m, l, hl, ?_, (hs _).1⟩
  rw [(hs _).2]; exact sub_add_cancel _ _

omit [CharP F 2] in
theorem exists_scalar [Fintype F] (hq : 4 ≤ Fintype.card F) :
    ∃ z : F, z ≠ 0 ∧ z ≠ 1 := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset F) ⊆ {0,1} := by
    intro z hz
    by_cases hz0 : z=0
    · simp [hz0]
    · simp [h z hz0]
  have hh := Finset.card_le_card hs
  have hh' : Fintype.card F ≤ 2 := by simpa using hh
  omega

private def eps (r : ℕ) : PowerSeries F := if r%2=0 then 0 else X^(r-1)

private structure TailPair (r : ℕ) where
  letters : Bool → List F
  good : ∀ i, Good r (letters i)
  bottom : ∀ i, ((identityFrame F).word false (letters i)).c = X^r
  diagonal : ∀ i, ((identityFrame F).word false (letters i)).a =
    ((identityFrame F).word false (letters i)).d + eps r
  toggle : ∀ i, ((identityFrame F).word false (letters (!i))).d =
    ((identityFrame F).word false (letters i)).d + X^(r-1)

private theorem triple (w : F) (hw : w ≠ 0) :
    (identityFrame F).word false [w⁻¹, w^2, w⁻¹] =
      (⟨1 + C w*X, C (w^2), X^2, 1 + C w*X⟩ : Frame F) := by
  have h₁ : C (w⁻¹) * C (w^2) = (C w : PowerSeries F) := by
    rw [← map_mul]; congr 1; field_simp
  have h₂ : C w * C (w⁻¹) = (1 : PowerSeries F) := by
    rw [← map_mul, mul_inv_cancel₀ hw, map_one]
  ext1 <;> simp only [Frame.word, Frame.step, Bool.false_eq_true, Bool.not_false,
    Bool.not_true, ↓reduceIte, Frame.lower, Frame.upper, identityFrame,
    mul_one, mul_zero, add_zero, zero_add]
  · rw [show X * (C (w⁻¹) * C (w^2)) = (C w : PowerSeries F)*X by rw [h₁]; ring]
  · linear_combination (norm := skip) ((X : PowerSeries F)^2 * C (w⁻¹)) * h₁ + (X : PowerSeries F)^2 * h₂
    ring_nf
    simp [CharTwo.two_eq_zero]
  · linear_combination X * h₁

private theorem pair_two [Fintype F] (hq : 4 ≤ Fintype.card F) : Nonempty (TailPair (F := F) 2) := by
  obtain ⟨z, hz, hz1⟩ := exists_scalar hq
  let w : Bool → F := fun i => if i then z+1 else z
  have hw : ∀ i, w i ≠ 0 := by
    intro i; cases i
    · exact hz
    · exact fun h => hz1 (CharTwo.add_eq_zero.mp h)
  let l : Bool → List F := fun i => [(w i)⁻¹, (w i)^2, (w i)⁻¹]
  have he i := triple (w i) (hw i)
  refine ⟨⟨l, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    refine ⟨by norm_num [l], ?_⟩
    intro a ha
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact inv_ne_zero (hw i)
    · exact pow_ne_zero _ (hw i)
    · exact inv_ne_zero (hw i)
  · intro i; exact congrArg Frame.c (he i)
  · intro i; simp [l, he, eps]
  · intro i
    rw [triple _ (hw (!i)), triple _ (hw i)]
    cases i
    · simp [w, map_add, add_mul, add_assoc]
    · simp [w, map_add, add_mul, add_assoc, CharTwo.add_self_eq_zero]

private theorem word_det (l : List F) :
    ((identityFrame F).word false l).a * ((identityFrame F).word false l).d +
      ((identityFrame F).word false l).b * ((identityFrame F).word false l).c = 1 := by
  have h := Frame.word_det (identityFrame F) false l
  simpa only [Frame.det, identityFrame, one_mul, mul_zero, sub_zero,
    CharTwo.sub_eq_add, add_zero] using h

private theorem fold_entries (M : Frame F) (h : M.a*M.d+M.b*M.c=1) :
    let N := ((revMat M).upper 1).product M
    N.a = 1+M.c*M.d ∧ N.c=M.c^2 ∧ N.d=1+M.c*M.d := by
  dsimp [revMat, Frame.upper, Frame.product]
  simp only [map_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h
  · ring_nf
    simp [CharTwo.two_eq_zero]
  · linear_combination h

private theorem pair_double {n : ℕ} (hn : 2 ≤ n) (P : TailPair (F := F) n) :
    Nonempty (TailPair (F := F) (2*n)) := by
  choose l hl he using fun i => folded hn (P.good i)
  let M := fun i => (identityFrame F).word false (P.letters i)
  have hm i := fold_entries (M i) (word_det (P.letters i))
  have he' i : (identityFrame F).word false (l i) = ((revMat (M i)).upper 1).product (M i) := he i
  have hd i : ((identityFrame F).word false (l i)).d = 1+X^n*(M i).d := by
    rw [he']; exact (hm i).2.2.trans (by rw [show (M i).c=X^n from P.bottom i])
  refine ⟨⟨l, hl, ?_, ?_, ?_⟩⟩
  · intro i; rw [he', (hm i).2.1, show (M i).c=X^n from P.bottom i, ← pow_mul]
    congr 1; omega
  · intro i; rw [he', (hm i).1, (hm i).2.2]
    simp [eps]
  · intro i; rw [hd, hd, show (M (!i)).d=(M i).d+X^(n-1) from P.toggle i]
    rw [mul_add, ← pow_add]
    have hh : n+(n-1)=2*n-1 := by omega
    rw [hh]
    ring

private theorem pair_odd {n : ℕ} (hn : 2 ≤ n) (P : TailPair (F := F) n) :
    Nonempty (TailPair (F := F) (2*n-1)) := by
  let M := fun i => (identityFrame F).word false (P.letters i)
  let j : Bool → Bool := fun i => if n%2=0 then !i else i
  let t : PowerSeries F := X^(n-1)
  have hj i : (M (j i)).a = (M i).d+t := by
    by_cases he : n%2=0
    · simp only [j, he, ↓reduceIte, M, P.diagonal, eps]
      rw [P.toggle]; simp [t]
    · simpa only [j, he, ↓reduceIte, eps, M, t] using P.diagonal i
  have hi i : (M i).a = (M (j i)).d+t := by
    by_cases he : n%2=0
    · simp only [j, he, ↓reduceIte, M, P.diagonal, eps]
      rw [P.toggle]; simp [t, add_assoc, CharTwo.add_self_eq_zero]
    · simpa only [j, he, ↓reduceIte, eps, M, t] using P.diagonal i
  have hc i : ((M (j i)).product (M i)).c = X^(2*n-1) := by
    dsimp [Frame.product]
    rw [show (M (j i)).c=X^n from P.bottom _, show (M i).c=X^n from P.bottom _, hi]
    have hh : n+(n-1)=2*n-1 := by omega
    calc
      X^n*((M (j i)).d+t)+(M (j i)).d*X^n = X^n*t := by
        ring_nf; simp [CharTwo.two_eq_zero]
      _ = X^(2*n-1) := by dsimp [t]; rw [← pow_add, hh]
  choose l hl he using fun i => merged hn (P.good (j i)) (P.good i) (hc i)
  have hd i : ((identityFrame F).word false (l i)).d = 1+t*(M i).d := by
    rw [he]
    dsimp [Frame.product]
    rw [← word_det (P.letters i), hi]
    change (M (j i)).c*(M i).b+(M (j i)).d*(M i).d =
      ((M (j i)).d+t)*(M i).d+(M i).b*(M i).c+t*(M i).d
    rw [show (M (j i)).c=X^n from P.bottom _, show (M i).c=X^n from P.bottom _]
    ring_nf; simp [CharTwo.two_eq_zero]
  have ha i : ((identityFrame F).word false (l i)).a = 1+t*(M (j i)).a := by
    rw [he]
    dsimp [Frame.product]
    rw [← word_det (P.letters (j i))]
    change (M (j i)).a*(M i).a+(M (j i)).b*(M i).c =
      (M (j i)).a*(M (j i)).d+(M (j i)).b*(M (j i)).c+t*(M (j i)).a
    rw [hi i, show (M (j i)).c=X^n from P.bottom _, show (M i).c=X^n from P.bottom _]
    ring
  refine ⟨⟨l, hl, ?_, ?_, ?_⟩⟩
  · intro i; rw [he]; exact hc i
  · intro i; rw [ha, hd, hj]
    have hodd : (2*n-1)%2 ≠ 0 := by omega
    have hh : (n-1)+(n-1)=2*n-1-1 := by omega
    simp only [eps, hodd, ↓reduceIte]
    rw [show X^(2*n-1-1) = t*t by dsimp [t]; rw [← pow_add, hh]]
    ring
  · intro i; rw [hd, hd, show (M (!i)).d=(M i).d+X^(n-1) from P.toggle i]
    have hh : (n-1)+(n-1)=2*n-1-1 := by omega
    rw [show X^(2*n-1-1) = t*t by dsimp [t]; rw [← pow_add, hh]]
    change 1+t*((M i).d+t)=1+t*(M i).d+t*t
    ring

private theorem pair_exists [Fintype F] (hq : 4 ≤ Fintype.card F)
    (r : ℕ) (hr : 2 ≤ r) : Nonempty (TailPair (F := F) r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hbase : r=2
    · subst r; exact pair_two hq
    let n := (r+1)/2
    have hn : 2 ≤ n := by dsimp [n]; omega
    have hnr : n < r := by dsimp [n]; omega
    obtain ⟨P⟩ := ih n hnr hn
    by_cases he : r%2=0
    · have hh : r=2*n := by dsimp [n]; omega
      rw [hh]; exact pair_double hn P
    · have hh : r=2*n-1 := by dsimp [n]; omega
      rw [hh]; exact pair_odd hn P

theorem even_tail [Fintype F] (hq : 4 ≤ Fintype.card F) {r : ℕ}
    (hr : 4 ≤ r) (ho : r%2=0) :
    ∃ l : List F, Good r l ∧ ((identityFrame F).word false l).c = X^r ∧
      ((identityFrame F).word false l).a = ((identityFrame F).word false l).d ∧
      ((identityFrame F).word false l).m = 1 := by
  let n := r/2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have heq : r=2*n := by dsimp [n]; omega
  obtain ⟨P⟩ := pair_exists hq n hn
  let M := (identityFrame F).word false (P.letters false)
  obtain ⟨l, hl, he⟩ := folded hn (P.good false)
  have hm := fold_entries M (word_det (P.letters false))
  have hv : M.valid := Frame.word_valid (by simp [Frame.valid, identityFrame]) _ _
  have hb : (((revMat M).upper 1).product M).b = M.d^2 := by
    dsimp [Frame.product, Frame.upper, revMat]
    simp only [map_one, one_mul]
    ring_nf; simp [CharTwo.two_eq_zero]
  refine ⟨l, heq.symm ▸ hl, ?_, ?_, ?_⟩
  · rw [he, hm.2.1, show M.c=X^n from P.bottom false, ← pow_mul, heq]
    congr 1; omega
  · rw [he, hm.1, hm.2.2]
  · rw [he]
    change coeff 0 (((revMat M).upper 1).product M).b = 1
    rw [hb]
    simp [coeff_zero_eq_constantCoeff, show constantCoeff M.d=1 from (by simpa only [coeff_zero_eq_constantCoeff] using hv.2.2)]

theorem folded_pair [Fintype F] (hq : 4 ≤ Fintype.card F) {r : ℕ} (hr : 2 ≤ r) :
    ∃ l : Bool → List F, (∀ i, Good r (l i)) ∧
      (∀ i, ((identityFrame F).word false (l i)).c = X^r) ∧
      (∀ i, ((identityFrame F).word false (l i)).a =
        ((identityFrame F).word false (l i)).d +
          (if r%2=0 then 0 else X^(r-1))) ∧
      ∀ i, ((identityFrame F).word false (l (!i))).d =
        ((identityFrame F).word false (l i)).d + X^(r-1) := by
  obtain ⟨P⟩ := pair_exists hq r hr
  exact ⟨P.letters, P.good, P.bottom, P.diagonal, P.toggle⟩

theorem point_words [Fintype F] (hq : 4 ≤ Fintype.card F) {r : ℕ} (hr : 2 ≤ r) :
    AllWords F r true := by
  obtain ⟨l, hl, hc, ha, _⟩ := folded_pair hq hr
  apply point_from_tail (hl false) (hc false)
  rw [ha false]
  have hadd (a b : PowerSeries F) : a+b+a=b := by
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [hadd]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Fan
