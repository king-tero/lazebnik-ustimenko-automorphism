import Fan.Orders

/-! The diagonal is visible on both sides. The next upper coefficient is not. -/

namespace Fan
open Ustimenko PowerSeries

variable {F : Type*} [Field F] {n : ℕ} {u v : Frame F} {a b x y : F}

private theorem read_mod {A B : PowerSeries F} {j : ℕ} (h : ModX n A B) (hj : j < n) :
    coeff j A = coeff j B := by
  obtain ⟨e,rfl⟩ := h
  rw [map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

theorem High.hidden (hu : High n u a x) (hv : High n v b y) (h : x*a=y*b) :
    Seen (n+1) true u v := by
  simp only [Seen, ↓reduceIte, Nat.add_sub_cancel]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rw [read_mod hu.A hj, read_mod hv.A hj, h]
  · intro j hj
    rw [read_mod hu.B (j:=j) (by omega), read_mod hv.B (j:=j) (by omega)]
    simp only [coeff_C_mul, coeff_X_pow, ite_eq_right (show j ≠ n by omega), mul_zero]
  · intro j hj
    rw [read_mod hu.Cc hj, read_mod hv.Cc hj]
  · intro j hj
    rw [read_mod hu.D hj, read_mod hv.D hj, h]

theorem High.visible (hu : High n u a x) (hv : High n v b y) (hx : x≠0) (ha : a≠0)
    (he : Seen (n+1) false u v) : x=y := by
  have h₁ := he.1 n (Nat.lt_succ_self _)
  have h₂ := he.2.1 n (Nat.lt_succ_self _)
  rw [read_mod hu.A (Nat.lt_succ_self _), read_mod hv.A (Nat.lt_succ_self _)] at h₁
  rw [read_mod hu.B (Nat.lt_succ_self _), read_mod hv.B (Nat.lt_succ_self _)] at h₂
  simp only [map_add, add_right_inj, coeff_C_mul, coeff_X_pow,
    ↓reduceIte, mul_one] at h₁ h₂
  apply mul_right_cancel₀ (mul_ne_zero hx ha)
  linear_combination h₂ - y*h₁

end Fan
