import Fan.Flip
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace Fan
open Ustimenko PowerSeries SimpleGraph
variable {F : Type*} [Field F]

private def coord (v : Vertex F 3) (i : Fin 3) : F :=
  v.elim (fun w => w i) (fun w => w i)

private theorem line_coords (s b c d : F) :
    coord (finish 3 false s [b,c,d]) 0 = b+d ∧
    coord (finish 3 false s [b,c,d]) 1 = s*(b+d)+c*d ∧
    coord (finish 3 false s [b,c,d]) 2 = (s+c)*(s*(b+d)+c*d)-s*b*c := by
  simp [coord, finish, Frame.word, Frame.step, Frame.lower, Frame.upper,
    identityFrame, Frame.endpt, restrict, Frame.line, Frame.x, Frame.m, coeff_X]
  constructor <;> ring

private theorem line_last (s b c d : F) :
    lastLabel false s [b,c,d] = s+c := by
  simp [lastLabel, Frame.word, Frame.step, Frame.lower, Frame.upper,
    identityFrame, Frame.x]

private theorem point_end (s : F) :
    finish 3 true s [1,1,-1] = finish 3 true 0 [1,1,-1] := by
  apply congrArg Sum.inl
  funext i
  fin_cases i <;>
    simp [Frame.word, Frame.step, Frame.lower, Frame.upper,
      identityFrame, restrict, Frame.point, Frame.x]

private theorem point_last (s : F) : lastLabel true s [1,1,-1] = s+1 := by
  simp [lastLabel, Frame.word, Frame.step, Frame.lower, Frame.upper,
    identityFrame, Frame.m]

private theorem line_path {s : F} {l : List F} {z : Vertex F 3}
    (hl : Good 2 l) (hz : finish 3 false s l=z) :
    lastLabel false s l ≠ s ∧
    lastLabel false s l * coord z 0 - coord z 1 ≠ 0 ∧
    s*(lastLabel false s l * coord z 0 - coord z 1) =
      lastLabel false s l * coord z 1 - coord z 2 := by
  obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp hl.1
  have hn : b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by simpa [Good] using hl.2
  obtain ⟨h0,h1,h2⟩ := line_coords s b c d
  rw [hz] at h0 h1 h2
  rw [line_last]
  have he : (s+c)*coord z 0-coord z 1=b*c := by rw [h0,h1]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    apply hn.2.1
    linear_combination hh
  · rw [he]; exact mul_ne_zero hn.1 hn.2.1
  · rw [he,h2,h1]; ring

private theorem point_labels : AllLabels F 2 3 true := by
  refine ⟨finish 3 true 0 [1,1,-1], ?_, ?_⟩
  · intro s
    exact ⟨[1,1,-1], by simp [Good], point_end s⟩
  · intro m
    refine ⟨m-1, [1,1,-1], by simp [Good], ?_, point_end (m-1)⟩
    rw [point_last]; ring

private theorem no_line_labels (h2 : (2 : F) ≠ 0) : ¬ AllLabels F 2 3 false := by
  rintro ⟨z, hs, hm⟩
  have hB : coord z 0 = 0 := by
    by_contra hb
    obtain ⟨s,l,hl,hlast,hz⟩ := hm (coord z 1 / coord z 0)
    have hp := (line_path hl hz).2.1
    rw [hlast, div_mul_cancel₀ _ hb, sub_self] at hp
    exact hp rfl
  have hY : coord z 1 ≠ 0 := by
    obtain ⟨l,hl,hz⟩ := hs 0
    simpa [hB] using (line_path hl hz).2.1
  let s := coord z 2 / (2*coord z 1)
  obtain ⟨l,hl,hz⟩ := hs s
  obtain ⟨hne,_,he⟩ := line_path hl hz
  rw [hB, mul_zero, zero_sub] at he
  apply hne
  dsimp [s] at he ⊢
  field_simp at he ⊢
  linear_combination -he

theorem odd_three [Fintype F] (ho : Odd (Fintype.card F)) :
    ¬ ∃ f : Auto F 3, Flip f := by
  have h2 : (2 : F) ≠ 0 := by
    intro hz
    have hd : ringChar F ∣ 2 := (ringChar.spec F 2).mp hz
    have hc : ringChar F = 2 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h | h
      · have hh := ringChar.spec F 1
        rw [h] at hh
        have : (1 : F)=0 := by simpa using hh.mpr (by simp)
        exact False.elim (one_ne_zero this)
      · exact h
    have he := FiniteField.even_card_iff_char_two.mp hc
    have hh := Nat.odd_iff.mp ho
    omega
  rintro ⟨f,hf⟩
  have hp := (routes_iff (F := F) (r := 2) (k := 3) (by decide) (by decide) true).mpr
    point_labels
  have hq := hp.map f
  rw [hf true] at hq
  exact no_line_labels h2
    ((routes_iff (F := F) (r := 2) (k := 3) (by decide) (by decide) false).mp hq)

end Fan
