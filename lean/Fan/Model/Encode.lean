import Fan.Model.Graph

/-!
Reading and packing the coordinates. A balanced frame has constant matrix U(m)
and determinant 1 modulo the square of the variable. This is precisely the
compatibility needed at the second and third incidence equations.
-/

noncomputable section
namespace Ustimenko.Frame
open PowerSeries
variable {F : Type*} [Field F]

def balanced (w : Frame F) : Prop :=
  w.valid ∧ coeff 1 w.a + coeff 1 w.d = w.x * w.m

def point (w : Frame F) (i : ℕ) : F :=
  if i = 1 then w.x else
  match i % 4 with
  | 0 => w.m * coeff (i / 4) w.a - coeff (i / 4) w.b
  | 1 => w.m * coeff (i / 4 + 1) w.c - coeff (i / 4 + 1) w.d
  | 2 => coeff (i / 4 + 1) w.a
  | _ => coeff (i / 4 + 2) w.c

def line (w : Frame F) (i : ℕ) : F :=
  if i = 1 then w.m else
  match i % 4 with
  | 0 => coeff (i / 4) w.b
  | 1 => coeff (i / 4 + 1) w.d
  | 2 => w.x * coeff (i / 4) w.b - coeff (i / 4 + 1) w.a
  | _ => w.x * coeff (i / 4 + 1) w.d - coeff (i / 4 + 2) w.c

@[simp] theorem point_first (w : Frame F) : w.point 1 = w.x := by simp [point]
@[simp] theorem line_first (w : Frame F) : w.line 1 = w.m := by simp [line]

theorem incident (w : Frame F) (hw : w.balanced) (k : ℕ) : Incident k w.point w.line := by
  have hd : coeff 1 w.d = w.x * w.m - coeff 1 w.a := by linear_combination hw.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp [point, line, m]
  · intro _; simp [point, line, hd, m]
  all_goals
    intro j _
    simp [point, line, Nat.add_div, Nat.add_mod, Nat.add_assoc, mul_comm]

theorem point_upper (w : Frame F) (hw : w.balanced) (s : F) :
    (w.upper s).point = w.point := by
  funext i
  by_cases hi : i = 1
  · simp [hi]
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have ha := hw.1.1
  simp only [point, hi, ↓reduceIte]
  interval_cases h : i % 4 <;> simp only [upper, m, map_add, coeff_C_mul, ha, mul_one] <;> ring

theorem line_lower (w : Frame F) (hw : w.balanced) (s : F) :
    (w.lower s).line = w.line := by
  funext i
  by_cases hi : i = 1
  · simp [hi]
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hd : constantCoeff w.d = 1 := by simpa only [coeff_zero_eq_constantCoeff] using hw.1.2.2
  simp only [line, hi, ↓reduceIte]
  interval_cases h : i % 4 <;>
    simp only [lower, x, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hd, mul_one,
      show i / 4 + 2 = (i / 4 + 1) + 1 by omega] <;> ring

def pack (p l : ℕ → F) : Frame F :=
  ⟨PowerSeries.mk (fun n => if n = 0 then 1 else p (4*n-2)),
   PowerSeries.mk (fun n => if n = 0 then l 1 else l (4*n)),
   PowerSeries.mk (fun n => if n = 0 then 0 else if n = 1 then p 1 else p (4*n-5)),
   PowerSeries.mk (fun n => if n = 0 then 1 else if n = 1 then p 1*l 1-p 2 else l (4*n-3))⟩

theorem pack_balanced (p l : ℕ → F) : (pack p l).balanced := by
  simp [balanced, valid, pack, x, m]

theorem represent {k : ℕ} {p l : ℕ → F} (h : Incident k p l) :
    ∃ w : Frame F, w.balanced ∧ Agree k w.point p ∧ Agree k w.line l := by
  refine ⟨pack p l, pack_balanced p l, ?_, ?_⟩
  · intro i hi hik
    by_cases h1 : i = 1
    · simp [h1, point, pack, x]
    have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize hn : i / 4 = n at *
    interval_cases hmod : i % 4
    · have he : i = 4*(n-1)+4 := by omega
      have hn0 : n ≠ 0 := by omega
      have hi2 : i-2 = 4*(n-1)+2 := by omega
      have hi0 : 4*n = i := by omega
      have hh := h.2.2.1 (n-1) (by omega)
      simp [point, hmod, h1, hn, pack, m, hn0, hi0, hi2]
      rw [← he] at hh
      linear_combination -hh
    · have he : i = 4*(n-1)+5 := by omega
      have hn0 : n ≠ 0 := by omega
      have hi3 : 4*(n+1)-5 = 4*(n-1)+3 := by omega
      have hi1 : 4*(n+1)-3 = i := by omega
      have hh := h.2.2.2.1 (n-1) (by omega)
      simp [point, hmod, h1, hn, pack, m, hn0, hi1, hi3]
      rw [← he] at hh
      linear_combination -hh
    · have he : 4*(n+1)-2 = i := by omega
      simp [point, hmod, h1, hn, pack, he]
    · have he : 4*(n+2)-5 = i := by omega
      simp [point, hmod, h1, hn, pack, he]
  · intro i hi hik
    by_cases h1 : i = 1
    · simp [h1, line, pack, m]
    have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize hn : i / 4 = n at *
    interval_cases hmod : i % 4
    · have hn0 : n ≠ 0 := by omega
      have he : 4*n = i := by omega
      simp [line, hmod, h1, hn, pack, hn0, he]
    · have hn0 : n ≠ 0 := by omega
      have he : 4*(n+1)-3 = i := by omega
      simp [line, hmod, h1, hn, pack, hn0, he]
    · have he : 4*(n+1)-2 = i := by omega
      by_cases hn0 : n = 0
      · have hi2 : i = 2 := by omega
        simp [line, hi2, pack, x]
        linear_combination -h.1 (by omega)
      · have hi4 : 4*n = 4*(n-1)+4 := by omega
        have hh := h.2.2.2.2.1 (n-1) (by omega)
        have hi6 : 4*(n-1)+6 = i := by omega
        simp [line, hmod, h1, hn, pack, x, hn0, he, hi4]
        rw [hi6] at hh
        linear_combination -hh
    · have he : 4*(n+2)-5 = i := by omega
      by_cases hn0 : n = 0
      · have hi3 : i = 3 := by omega
        simp [line, hi3, pack, x]
        have hh2 := h.1 (by omega)
        have hh3 := h.2.1 (by omega)
        linear_combination -p 1 * hh2 - hh3
      · have hi5 : 4*(n+1)-3 = 4*(n-1)+5 := by omega
        have hi7 : 4*(n-1)+7 = i := by omega
        have hh := h.2.2.2.2.2 (n-1) (by omega)
        simp [line, hmod, h1, hn, pack, x, hn0, he, hi5]
        rw [hi7] at hh
        linear_combination -hh

theorem upper_balanced (w : Frame F) (hw : w.balanced) (s : F) :
    (w.upper s).balanced := by
  refine ⟨w.upper_valid hw.1 s, ?_⟩
  rw [upper_x, upper_m w hw.1]
  change coeff 1 w.a + coeff 1 (w.d + C s * w.c) = _
  simp only [map_add, coeff_C_mul]
  change coeff 1 w.a + (coeff 1 w.d + s * w.x) = _
  rw [← add_assoc, hw.2]
  ring

theorem lower_balanced (w : Frame F) (hw : w.balanced) (s : F) :
    (w.lower s).balanced := by
  refine ⟨w.lower_valid hw.1 s, ?_⟩
  rw [lower_x w hw.1, lower_m]
  change coeff 1 (w.a + X * (C s * w.b)) + coeff 1 w.d = _
  simp only [map_add, coeff_succ_X_mul, coeff_C_mul]
  change (coeff 1 w.a + s * w.m) + coeff 1 w.d = _
  rw [add_right_comm, hw.2]
  ring

end Ustimenko.Frame
