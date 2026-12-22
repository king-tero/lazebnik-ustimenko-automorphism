import Fan.Model.Word

/-! A split before the last min(L−1,N−1) letters detects a nonzero
coefficient in the bottom row of a short reduced word. -/

noncomputable section
namespace Ustimenko
open PowerSeries
variable {F : Type*} [Field F]

private def Bounded (n : ℕ) (w : Frame F) : Prop :=
  (∀ i, n + 1 < 2*i → coeff i w.c = 0) ∧
  (∀ i, n < 2*i → coeff i w.d = 0)

private theorem bound_id : Bounded 0 (identityFrame F) := by
  constructor
  · intro i hi; simp [identityFrame]
  · intro i hi; have : i ≠ 0 := by omega
    simp [identityFrame, this]

private theorem bound_step {n : ℕ} {w : Frame F} (h : Bounded n w)
    (u : Bool) (s : F) : Bounded (n+1) (w.step u s) := by
  cases u
  · constructor
    · intro i hi
      have hi0 : i ≠ 0 := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      simp [Frame.step, Frame.lower, h.1 (k+1) (by omega), h.2 k (by omega)]
    · intro i hi
      exact h.2 i (by omega)
  · constructor
    · intro i hi
      exact h.1 i (by omega)
    · intro i hi
      simp [Frame.step, Frame.upper, h.2 i (by omega), h.1 i (by omega)]

private theorem bound_word {n : ℕ} {w : Frame F} (h : Bounded n w)
    (u : Bool) (l : List F) : Bounded (n+l.length) (w.word u l) := by
  induction l generalizing n w u with
  | nil => simpa [Frame.word] using h
  | cons s l ih =>
    simpa [Frame.word, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (bound_step h u s) (!u)

private def Leading (n : ℕ) (w : Frame F) : F :=
  if n % 2 = 0 then coeff (n/2) w.d else coeff ((n+1)/2) w.c

private theorem leading_step {n : ℕ} {w : Frame F} (h : Bounded n w)
    (s : F) : Leading (n+1) (w.step (decide (n%2=1)) s) = s * Leading n w := by
  have hn := Nat.mod_lt n (by omega : 0 < 2)
  by_cases he : n % 2 = 0
  · have he' : (n+1)%2 ≠ 0 := by omega
    have hd : (n+1+1)/2 = n/2+1 := by omega
    simp only [Leading, he, ite_true, he', ite_false]
    simp [Frame.step, Frame.lower, hd, h.1 (n/2+1) (by omega)]
  · have he' : n%2=1 := by omega
    have he'' : (n+1)%2=0 := by omega
    simp [Leading, he', he'', Frame.step, Frame.upper,
      h.2 ((n+1)/2) (by omega)]

private theorem leading_word {n : ℕ} {w : Frame F} (h : Bounded n w)
    (l : List F) :
    Leading (n+l.length) (w.word (decide (n%2=1)) l) = l.prod * Leading n w := by
  induction l generalizing n w with
  | nil => simp [Frame.word]
  | cons s l ih =>
    have hb : decide ((n+1)%2=1) = !(decide (n%2=1)) := by
      have := Nat.mod_lt n (by omega : 0<2)
      by_cases he : n%2=1 <;> simp [he] <;> omega
    have hh := ih (bound_step h (decide (n%2=1)) s)
    rw [leading_step h] at hh
    simpa [Frame.word, hb, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.prod_cons, mul_assoc, mul_comm, mul_left_comm] using hh

theorem tail_top {l : List F} {r : ℕ} (hl : l.length+1=2*r) :
    coeff r ((identityFrame F).word false l).c = l.prod := by
  have he := leading_word (F := F) bound_id l
  have hp : l.length % 2 ≠ 0 := by omega
  have hd : (l.length+1)/2=r := by omega
  simpa [Leading, hp, hd, identityFrame] using he

theorem tail_dtop {l : List F} {r : ℕ} (hl : l.length=2*r) :
    coeff r ((identityFrame F).word false l).d = l.prod := by
  have he := leading_word (F := F) bound_id l
  have hp : l.length % 2 = 0 := by omega
  have hd : l.length/2=r := by omega
  simpa [Leading, hp, hd, identityFrame] using he

theorem tail_bottom_bound (l : List F) :
    (∀ i, l.length + 1 < 2*i → coeff i ((identityFrame F).word false l).c = 0) ∧
    (∀ i, l.length < 2*i → coeff i ((identityFrame F).word false l).d = 0) := by
  simpa [Bounded] using bound_word (F := F) bound_id false l

private theorem bottom_id_word_lower (l : List F) (hnz : ∀ s ∈ l, s ≠ 0) :
    Leading l.length ((identityFrame F).word false l) ≠ 0 := by
  have hl : l.prod ≠ 0 := List.prod_ne_zero (fun h => hnz 0 h rfl)
  simpa [Leading, identityFrame] using
    (show Leading (0+l.length) ((identityFrame F).word false l) ≠ 0 by
      rw [show false = decide ((0:ℕ)%2=1) from rfl, leading_word bound_id]
      simpa [Leading, identityFrame] using hl)

private def flip (u : Bool) (n : ℕ) : Bool := if n%2=0 then u else !u

private theorem flip_succ (u : Bool) (n : ℕ) : flip u (n+1) = flip (!u) n := by
  have := Nat.mod_lt n (by omega : 0<2)
  by_cases h : n%2=0 <;> cases u <;> simp [flip, h] <;> omega

private theorem word_append (w : Frame F) (u : Bool) (l r : List F) :
    w.word u (l++r) = (w.word u l).word (flip u l.length) r := by
  induction l generalizing w u with
  | nil => simp [Frame.word, flip]
  | cons s l ih => simp [Frame.word, ih, flip_succ]

private theorem same_step {N : ℕ} {w v : Frame F} (h : Frame.SameBottom N w v)
    (u : Bool) (s : F) : Frame.SameBottom N (w.step u s) (v.step u s) := by
  cases u
  · constructor
    · intro i hi
      cases i with
      | zero => simpa [Frame.step, Frame.lower] using h.1 0 (by omega)
      | succ i =>
        simp [Frame.step, Frame.lower, h.1 (i+1) hi, h.2 i (by omega)]
    · intro i hi; exact h.2 i hi
  · constructor
    · intro i hi; exact h.1 i hi
    · intro i hi; simp [Frame.step, Frame.upper, h.1 i (by omega), h.2 i hi]

private theorem step_cancel (w : Frame F) (u : Bool) (s : F) :
    (w.step u s).step u (-s) = w := by
  cases u <;> ext <;> simp [Frame.step, Frame.upper, Frame.lower]

private def backwards (w : Frame F) (u : Bool) : List F → Frame F
  | [] => w
  | s::l => (backwards w (!u) l).step u (-s)

private theorem backwards_cancel (w : Frame F) (u : Bool) (l : List F) :
    backwards (w.word u l) u l = w := by
  induction l generalizing w u with
  | nil => rfl
  | cons s l ih =>
    simp only [Frame.word, backwards]
    rw [ih, step_cancel]

private theorem same_backwards {N : ℕ} {w v : Frame F} (h : Frame.SameBottom N w v)
    (u : Bool) (l : List F) : Frame.SameBottom N (backwards w u l) (backwards v u l) := by
  induction l generalizing w v u with
  | nil => exact h
  | cons s l ih => exact same_step (ih h (!u)) u (-s)

private theorem backwards_word (w : Frame F) (u : Bool) (l : List F) :
    backwards w u l = w.word (!(flip u l.length)) (l.reverse.map fun s => -s) := by
  induction l generalizing w u with
  | nil => rfl
  | cons s l ih =>
    simp only [backwards, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, word_append, List.length_map, List.length_reverse, Frame.word]
    congr 1
    · simp [flip_succ]
    · have hf : flip (!(flip (!u) l.length)) l.length = u := by
        unfold flip
        split <;> cases u <;> rfl
      simpa only [List.length_cons, flip_succ] using hf.symm

private theorem bound_prefix (l : List F) (hl : 1 ≤ l.length) :
    Bounded (l.length-1) ((identityFrame F).word true l) := by
  cases l with
  | nil => simp at hl
  | cons s l =>
    have hb : Bounded 0 ((identityFrame F).step true s) := by
      simpa [Bounded, Frame.step, Frame.upper, identityFrame] using (bound_id (F := F))
    simpa [Frame.word] using bound_word hb false l

private theorem leading_zero {n j : ℕ} {w : Frame F} (h : Bounded n w) (hj : n<j) :
    Leading j w = 0 := by
  unfold Leading
  have := Nat.mod_lt j (by omega : 0<2)
  split
  · exact h.2 _ (by omega)
  · exact h.1 _ (by omega)

private theorem leading_same {N j : ℕ} {w v : Frame F} (h : Frame.SameBottom N w v)
    (hj : j<N) : Leading j w = Leading j v := by
  unfold Leading
  have := Nat.mod_lt j (by omega : 0<2)
  split
  · exact h.2 _ (by omega)
  · exact h.1 _ (by omega)

theorem no_short_word {N : ℕ} (hN : 4 ≤ N) (l : List F)
    (hmin : 2 ≤ l.length) (hmax : l.length ≤ 2*N-2)
    (heven : l.length % 2 = 0) (hnz : ∀ s ∈ l.tail, s ≠ 0) :
    ¬ Frame.SameBottom N ((identityFrame F).word true l) (identityFrame F) := by
  intro h
  let j := min (l.length-1) (N-1)
  let k := l.length-j
  let p := l.take k
  let r := l.drop k
  have hjpos : 1 ≤ j := by dsimp [j]; omega
  have hjN : j < N := by dsimp [j]; omega
  have hjL : j < l.length := by dsimp [j]; omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkL : k ≤ l.length := by dsimp [k]; omega
  have hp : p.length = k := by simp [p, List.length_take, Nat.min_eq_left hkL]
  have hr : r.length = j := by simp [r, List.length_drop, k]; omega
  have hsmall : p.length-1 < j := by dsimp [j, k] at *; omega
  have hsplit : l = p ++ r := (List.take_append_drop k l).symm
  have hh : Frame.SameBottom N
      (((identityFrame F).word true p).word (flip true p.length) r) (identityFrame F) := by
    simpa only [hsplit, word_append] using h
  have hh' := same_backwards hh (flip true p.length) r
  rw [backwards_cancel, backwards_word] at hh'
  have hflag : (!(flip (flip true p.length) r.length)) = false := by
    have hsum : p.length + r.length = l.length := by omega
    have hpmod := Nat.mod_lt p.length (by omega : 0<2)
    have hrmod := Nat.mod_lt r.length (by omega : 0<2)
    have heq : (p.length+r.length)%2 = 0 := by omega
    unfold flip
    split <;> split <;> norm_num <;> omega
  rw [hflag] at hh'
  let q := r.reverse.map fun s => -s
  have hq : q.length = j := by simp [q, hr]
  have hqnonzero : ∀ s ∈ q, s ≠ 0 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have htr : t ∈ r := List.mem_reverse.mp ht
    have htt : t ∈ l.tail := by
      have hdrop : r = l.tail.drop (k-1) := by
        dsimp [r]
        rw [← List.drop_one, List.drop_drop]
        congr 1
        omega
      rw [hdrop] at htr
      exact List.mem_of_mem_drop htr
    exact neg_ne_zero.mpr (hnz t htt)
  have hn := bottom_id_word_lower q hqnonzero
  have hz := leading_zero (bound_prefix p (by omega)) hsmall
  have he := leading_same (j := j) hh' hjN
  rw [hz] at he
  apply hn
  simpa only [hq] using he.symm
end Ustimenko
