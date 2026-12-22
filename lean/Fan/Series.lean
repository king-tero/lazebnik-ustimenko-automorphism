import Fan.Orders

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

private theorem refl_mod (n : ℕ) (a : PowerSeries F) : ModX n a a := ⟨0, by ring⟩

private theorem add_mod {n : ℕ} {a b c d : PowerSeries F}
    (h : ModX n a b) (h' : ModX n c d) : ModX n (a+c) (b+d) := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  exact ⟨e+f,by ring⟩

private theorem mul_mod {n : ℕ} {a b c d : PowerSeries F}
    (h : ModX n a b) (h' : ModX n c d) : ModX n (a*c) (b*d) := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  exact ⟨e*d+b*f+X^n*e*f,by ring⟩

private theorem mono_mod {m n : ℕ} {a b : PowerSeries F}
    (h : ModX n a b) (hm : m ≤ n) : ModX m a b := by
  obtain ⟨e,he⟩ := h
  refine ⟨X^(n-m)*e,?_⟩
  rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le hm]

private theorem order_mul {m n : ℕ} {a b : PowerSeries F}
    (h : ModX m a 0) (h' : ModX n b 0) : ModX (m+n) (a*b) 0 := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  refine ⟨e*f,?_⟩
  simp only [zero_add] at he hf ⊢
  rw [he,hf,pow_add]
  ring

private theorem scale_mod {m n : ℕ} {a b : PowerSeries F}
    (h : ModX n a b) (c : PowerSeries F) :
    ModX (m+n) (c*X^m*a) (c*X^m*b) := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨c*e,?_⟩
  rw [pow_add]
  ring

private theorem square_mod [CharP F 2] {n : ℕ} {a b : PowerSeries F}
    (h : ModX n a b) : ModX (2*n) (a^2) (b^2) := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  obtain ⟨e,rfl⟩ := h
  refine ⟨e^2,?_⟩
  rw [add_sq,show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2]
  simp only [zero_mul,add_zero,mul_pow,← pow_mul,Nat.mul_comm n 2]

private theorem trans_mod {n : ℕ} {a b c : PowerSeries F}
    (h : ModX n a b) (h' : ModX n b c) : ModX n a c := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  exact ⟨e+f,by ring⟩

private theorem lead_order {n : ℕ} {a c : PowerSeries F}
    (h : ModX (n+1) a (c*X^n)) : ModX n a 0 := by
  apply trans_mod (mono_mod h (by omega))
  exact ⟨c,by ring⟩

private theorem near_one_mul {m n : ℕ} {a b : PowerSeries F}
    (h : ModX m a 1) (h' : ModX n b 0) : ModX (m+n) (a*b) b := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  exact ⟨e*f,by rw [pow_add]; ring⟩

private theorem upper_bracket [CharP F 2] (w : Frame F) (hw : w.det=1) (x : F) :
    bracket w ((identityFrame F).upper x) =
      ⟨1+C x*w.a*w.c, C x*(1+w.a^2)+(C x)^2*w.a*w.c,
        C x*w.c^2, 1+C x*w.a*w.c+(C x)^2*w.c^2⟩ := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have hd : w.a*w.d+w.b*w.c=1 := by simpa only [Frame.det,CharTwo.sub_eq_add] using hw
  apply Frame.ext <;> dsimp [bracket,Frame.product,revMat,Frame.upper,identityFrame]
  · linear_combination (norm := ring_nf) hd
  · linear_combination (norm := (ring_nf; simp [show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2])) C x * hd
  · ring_nf
    simp [show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2]
  · linear_combination (norm := (ring_nf; simp [show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2])) hd

private theorem lower_bracket [CharP F 2] (w : Frame F) (hw : w.det=1) (y : F) :
    bracket w ((identityFrame F).lower y) =
      ⟨1+(C y*X)*w.b*w.d+(C y*X)^2*w.b^2, (C y*X)*w.b^2,
        (C y*X)*(1+w.d^2)+(C y*X)^2*w.b*w.d, 1+(C y*X)*w.b*w.d⟩ := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have hd : w.a*w.d+w.b*w.c=1 := by simpa only [Frame.det,CharTwo.sub_eq_add] using hw
  apply Frame.ext <;> dsimp [bracket,Frame.product,revMat,Frame.lower,identityFrame]
  · linear_combination (norm := (ring_nf; simp [show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2])) hd
  · ring_nf
    simp [show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2]
  · linear_combination (norm := (ring_nf; simp [show (2 : PowerSeries F)=0 from CharP.cast_eq_zero _ 2])) (C y*X) * hd
  · linear_combination (norm := ring_nf) hd

theorem Low.up [CharP F 2] {n : ℕ} {w : Frame F} {d : F}
    (h : Low n w d) (hn : 3 ≤ n) (hw : w.det=1) (x : F) :
    High n (bracket w ((identityFrame F).upper x)) d x := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have hc := lead_order h.Cc
  have hac : ModX (n+1) (w.a*w.c) (C d*X^n) :=
    trans_mod (mono_mod (near_one_mul h.A hc) (by omega)) h.Cc
  have hc2 : ModX (n+2) (w.c^2) 0 := by
    simpa only [pow_two] using mono_mod (order_mul hc hc) (by omega : n+2 ≤ n+n)
  have ha2 : ModX (n+1) (1+w.a^2) 0 := by
    have hh := add_mod (refl_mod (2*(n-1)) (1 : PowerSeries F)) (square_mod h.A)
    simp only [one_pow,CharTwo.add_self_eq_zero] at hh
    exact mono_mod hh (by omega)
  have h1 : ModX (n+1) (C x*w.a*w.c) (C (x*d)*X^n) := by
    simpa only [map_mul,mul_assoc] using mul_mod (refl_mod (n+1) (C x)) hac
  have h2 : ModX (n+1) ((C x)^2*w.a*w.c) (C (x^2*d)*X^n) := by
    simpa only [map_mul,map_pow,mul_assoc] using mul_mod (refl_mod (n+1) ((C x)^2)) hac
  have h3 : ModX (n+2) (C x*w.c^2) 0 := by
    simpa only [mul_zero] using mul_mod (refl_mod (n+2) (C x)) hc2
  have h4 : ModX (n+1) ((C x)^2*w.c^2) 0 := by
    simpa only [mul_zero] using mul_mod (refl_mod (n+1) ((C x)^2))
      (mono_mod hc2 (by omega))
  rw [upper_bracket w hw x]
  refine ⟨?_,?_,?_,h3⟩
  · exact add_mod (refl_mod (n+1) 1) h1
  · simpa only [add_zero] using add_mod (add_mod (refl_mod (n+1) 1) h1) h4
  · have hh : ModX (n+1) (C x*(1+w.a^2)) 0 := by
      simpa only [mul_zero] using mul_mod (refl_mod (n+1) (C x)) ha2
    simpa only [zero_add] using add_mod hh h2

theorem High.down [CharP F 2] {n : ℕ} {w : Frame F} {d x : F}
    (h : High n w d x) (hn : 3 ≤ n) (hw : w.det=1) (y : F) :
    Low (n+2) (bracket w ((identityFrame F).lower y)) (y^2*(x^2*d)) := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have hb := lead_order h.B
  have hd : ModX n w.d 1 := by
    apply trans_mod (mono_mod h.D (by omega))
    exact ⟨C (x*d),by ring⟩
  have hbd : ModX (n+1) (w.b*w.d) (C (x^2*d)*X^n) := by
    have hh := near_one_mul hd hb
    rw [mul_comm w.d w.b] at hh
    exact trans_mod (mono_mod hh (by omega)) h.B
  have hb2 : ModX (2*n) (w.b^2) 0 := by
    simpa only [pow_two,← two_mul] using order_mul hb hb
  have hd2 : ModX (2*n) (1+w.d^2) 0 := by
    have hh := add_mod (refl_mod (2*n) (1 : PowerSeries F)) (square_mod hd)
    simpa only [one_pow,CharTwo.add_self_eq_zero] using hh
  have hbdo : ModX n (w.b*w.d) 0 := lead_order hbd
  have h1 : ModX (n+1) ((C y*X)*w.b*w.d) 0 := by
    have hh := scale_mod (m := 1) hbdo (C y)
    simpa only [pow_one,mul_zero,zero_add,Nat.add_comm 1 n,mul_assoc] using hh
  have h2 : ModX (n+2) ((C y*X)*w.b^2) 0 := by
    have hh := scale_mod (m := 1) hb2 (C y)
    simp only [pow_one,mul_zero] at hh
    exact mono_mod hh (by omega)
  have h3 : ModX (n+1) ((C y*X)^2*w.b^2) 0 := by
    simpa only [mul_zero] using mul_mod (refl_mod (n+1) ((C y*X)^2))
      (mono_mod hb2 (by omega))
  have h4 : ModX (n+3) ((C y*X)*(1+w.d^2)) 0 := by
    have hh := scale_mod (m := 1) hd2 (C y)
    simp only [pow_one,mul_zero] at hh
    exact mono_mod hh (by omega)
  have h5 : ModX (n+3) ((C y*X)^2*w.b*w.d) (C (y^2*(x^2*d))*X^(n+2)) := by
    have hh := scale_mod (m := 2) hbd ((C y)^2)
    rw [show 2+(n+1)=n+3 by omega] at hh
    simp only [map_mul,map_pow,mul_pow,pow_add] at hh ⊢
    convert hh using 1 <;> ring
  rw [lower_bracket w hw y]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [show n+2-1=n+1 by omega,add_zero] using
      add_mod (add_mod (refl_mod (n+1) 1) h1) h3
  · simpa only [show n+2-1=n+1 by omega,add_zero] using add_mod (refl_mod (n+1) 1) h1
  · exact h2
  · simpa only [zero_add,Nat.add_assoc] using add_mod h4 h5

theorem low_five [CharP F 2] (a b c : F) :
    Low 3 (lowStart a b c) (a^2*b*c*(b+c)) := by
  have : CharP (PowerSeries F) 2 := ((C (R := F)).charP_iff_charP 2).mp inferInstance
  have h2 : (2 : PowerSeries F) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 2) (b := 0)).mpr (by decide)
  have h4 : (4 : PowerSeries F) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 4) (b := 0)).mpr (by decide)
  have h5 : (5 : PowerSeries F) = 1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 5) (b := 1)).mpr (by decide)
  have h6 : (6 : PowerSeries F) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 6) (b := 0)).mpr (by decide)
  have h7 : (7 : PowerSeries F) = 1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 7) (b := 1)).mpr (by decide)
  have h8 : (8 : PowerSeries F) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 8) (b := 0)).mpr (by decide)
  have h10 : (10 : PowerSeries F) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 10) (b := 0)).mpr (by decide)
  have h13 : (13 : PowerSeries F) = 1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 13) (b := 1)).mpr (by decide)
  have h14 : (14 : PowerSeries F) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 14) (b := 0)).mpr (by decide)
  have h19 : (19 : PowerSeries F) = 1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using
      (CharP.cast_eq_iff_mod_eq (R := PowerSeries F) (p := 2) (a := 19) (b := 1)).mpr (by decide)
  let D : PowerSeries F := 1+C a*C b*X+(C a)^2*(C b)^2*X^2
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨C c*(C a)^2*C b*D+(C c)^2*(C a)^4*(C b)^2*X^2,?_⟩
    dsimp [lowStart,bracket,Frame.product,revMat,identityFrame,Frame.lower,Frame.upper,D]
    ring_nf
    simp only [h2,h4,h6,h7,h8,h13,mul_zero,mul_one,add_zero]
  · refine ⟨C c*(C a)^2*C b*D,?_⟩
    dsimp [lowStart,bracket,Frame.product,revMat,identityFrame,Frame.lower,Frame.upper,D]
    ring_nf
    simp only [h2,h5,h7,h8,mul_zero,mul_one,add_zero]
  · refine ⟨C c*(C a)^4*(C b)^2,?_⟩
    dsimp [lowStart,bracket,Frame.product,revMat,identityFrame,Frame.lower,Frame.upper]
    ring_nf
    simp only [h2,h4,h6,mul_zero,zero_add,add_zero]
  · refine ⟨(C c)^2*(C a)^3*(C b)^2+
      (C c*(C a)^4*(C b)^4+(C c)^2*(C a)^4*(C b)^3)*X,?_⟩
    dsimp [lowStart,bracket,Frame.product,revMat,identityFrame,Frame.lower,Frame.upper]
    simp only [map_mul,map_add,map_pow]
    ring_nf
    simp only [h2,h4,h5,h7,h8,h10,h14,h19,mul_zero,mul_one,zero_add,add_zero]

end Fan
