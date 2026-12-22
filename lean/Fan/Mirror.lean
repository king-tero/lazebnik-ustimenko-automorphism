import Fan.Dual

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

theorem mirror_seen {r : ℕ} {w v a b : Frame F} (h : Mirror w a) (g : Mirror v b) :
    Seen r true a b ↔ Seen r false w v := by
  rcases h with ⟨ha,hd,hc,hb⟩
  rcases g with ⟨ga,gd,gc,gb⟩
  simp only [Seen, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨hA,hB,hC,hD⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hd,gd] using hD
    · intro j hj
      have hh := hC (j+1) (by omega)
      simpa only [hc,gc,coeff_succ_X_mul] using hh
    · intro j hj
      rw [hb,gb]
      cases j with
      | zero => simp
      | succ j => simpa only [coeff_succ_X_mul] using hB j (by omega)
    · simpa only [ha,ga] using hA
  · rintro ⟨hA,hB,hC,hD⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [ha,ga] using hD
    · intro j hj
      have hh := hC (j+1) (by omega)
      simpa only [hb,gb,coeff_succ_X_mul] using hh
    · intro j hj
      rw [hc,gc]
      cases j with
      | zero => simp
      | succ j => simpa only [coeff_succ_X_mul] using hB j (by omega)
    · simpa only [hd,gd] using hA

end Fan
