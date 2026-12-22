import Fan.Order
import Fan.Dual

noncomputable section
namespace Fan
open Ustimenko PowerSeries
variable {F : Type*} [Field F]

private theorem product_top (n : ℕ) (p q s : PowerSeries F)
    (hq : coeff 0 q = 1) (hs : ∀ j < n, coeff j p = coeff j s) :
    coeff n (p*q)-coeff n (s*q) = coeff n p-coeff n s := by
  rw [← map_sub,← sub_mul,coeff_mul]
  rw [Finset.sum_eq_single (n,0)]
  · simp only [map_sub,hq,mul_one]
  · intro ij hij hne
    have hh := Finset.mem_antidiagonal.mp hij
    have hi : ij.1 < n := by
      by_contra hz
      apply hne
      exact Prod.ext (by omega) (by omega)
    simp only [map_sub,hs _ hi,sub_self,zero_mul]
  · intro hh
    exact False.elim (hh (Finset.mem_antidiagonal.mpr (by simp)))

theorem flagjet_mirror {k : ℕ} (_hk : 2 ≤ k) (ho : k%4 ≠ 3)
    {w v u z : Frame F} (_hw : w.balanced) (hv : v.balanced)
    (hd : w.det=1) (he : v.det=1) (ha : Mirror w u) (hb : Mirror v z)
    (h : FlagJet k w v) : FlagJet k u z := by
  have aext : ∀ n, 4*n ≤ k+3 → coeff n w.a = coeff n v.a := by
    intro n hn
    by_cases hn' : 4*n ≤ k+2
    · exact h.1 n hn'
    have heq : 4*n = k+3 := by omega
    have hc : ∀ j, j ≤ n → coeff j w.c = coeff j v.c := by
      intro j hj
      exact h.2.2.1 j (by omega)
    have hb' : ∀ j, j < n → coeff j w.b = coeff j v.b := by
      intro j hj
      exact h.2.1 j (by omega)
    have hd' : ∀ j, j ≤ n → coeff j w.d = coeff j v.d := by
      intro j hj
      exact h.2.2.2 j (by omega)
    have hbc := Frame.mul_coeff_congr n w.b w.c v.c hc
    have hbc' := Frame.mul_coeff_congr_strict n v.c w.b v.b hv.1.2.1 hb'
    have had := Frame.mul_coeff_congr n w.a w.d v.d hd'
    have hdet := congrArg (coeff n) (hd.trans he.symm)
    simp only [Frame.det,map_sub] at hdet
    rw [hbc,mul_comm w.b v.c,hbc',mul_comm v.c v.b,had] at hdet
    have hprod : coeff n (w.a*v.d) = coeff n (v.a*v.d) := by
      linear_combination hdet
    have ht := product_top n w.a v.d v.a hv.1.2.2
      (fun j hj => h.1 j (by omega))
    rw [hprod,sub_self] at ht
    exact (sub_eq_zero.mp ht.symm)
  rcases ha with ⟨ha,had,hac,hab⟩
  rcases hb with ⟨hb,hbd,hbc,hbb⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rw [ha,hb]
    exact h.2.2.2 j (by omega)
  · intro j hj
    have hh := h.2.2.1 (j+1) (by omega)
    rw [hab,hbb,coeff_succ_X_mul,coeff_succ_X_mul] at hh
    exact hh
  · intro j hj
    rw [hac,hbc]
    cases j with
    | zero => simp
    | succ j =>
      simp only [coeff_succ_X_mul]
      exact h.2.1 j (by omega)
  · intro j hj
    rw [had,hbd]
    exact aext j hj

end Fan
