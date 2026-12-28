import Stability.AppendixD.Offsets.Schedule

/-! # Recovering the arc offsets from the cyclic jumps

The pole indexed by i starts the negative arc with offset D i.
The next zero starts the positive arc with offset A i. The positive
arc at the end of the list wraps across the cut at zero. -/

noncomputable section
namespace Stability.Isolation.Clock
open Set Real Offsets
variable {m : ℕ} [NeZero m] {t : Endpoint m → ℝ}

structure Interlaces (t : Endpoint m → ℝ) : Prop where
  pair : ∀ i, t (i,false) < t (i,true)
  next : ∀ i j, i < j → t (i,true) < t (j,false)

theorem last_index (i : Fin m) : i ≤ 0-1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [Fin.le_iff_val_le_val,Fin.coe_sub_one,ite_eq_left rfl]
  omega

theorem prev_lt {i : Fin m} (hi : i ≠ 0) : i-1 < i := by
  have := Fin.val_ne_zero_iff.mpr hi
  rw [Fin.lt_def,Fin.val_sub_one_of_ne_zero hi]
  omega

theorem le_prev {i j : Fin m} (h : j < i) : j ≤ i-1 := by
  have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) h).ne'
  rw [Fin.le_iff_val_le_val,Fin.val_sub_one_of_ne_zero hi]
  omega

private theorem tail_sum (A : Fin m → ℝ) (i : Fin m) :
    ∑ j, (if j ≤ i then A (j-1) else 0) =
      A (0-1) + ∑ j, (if j < i then A j else 0) := by
  have h (j : Fin m) : (if j ≤ i then A (j-1) else 0) =
      (if j = 0 then A (0-1) else 0) + (if j-1 < i then A (j-1) else 0) := by
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left (Fin.zero_le _),ite_eq_left rfl,ite_eq_right (last_index i).not_gt,add_zero]
    have := Fin.val_ne_zero_iff.mpr hj
    have he : j-1 < i ↔ j ≤ i := by
      rw [Fin.lt_def,Fin.val_sub_one_of_ne_zero hj]
      omega
    simp [he,hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact congrArg (A (0-1) + ·)
    ((Equiv.subRight (1:Fin m)).sum_comp (fun j => if j < i then A j else 0))

namespace Interlaces
variable (h : Interlaces t)

omit [NeZero m] in
theorem poles (h : Interlaces t) : StrictMono fun i => t (i,false) :=
  fun i j hij => (h.pair i).trans (h.next i j hij)

omit [NeZero m] in
theorem zeros (h : Interlaces t) : StrictMono fun i => t (i,true) :=
  fun i j hij => (h.next i j hij).trans (h.pair j)

variable {A D : Fin m → ℝ} {b : Endpoint m → ℝ} {g : ℝ}
  {ht : ∀ j, t j ∈ Ioo 0 (2*π)} {hop : ∀ j, b j * jump A D j < 0}

private theorem value (x : ℝ) (i : Fin m)
    (hp : ∀ j, t (j,false) < x ↔ j ≤ i)
    (hz : ∀ j, t (j,true) < x ↔ j < i) :
    (schedule A D t b g ht hop).offset x = D i := by
  unfold Schedule.offset Schedule.crossed
  rw [Fintype.sum_prod_type]
  simp only [schedule,Fintype.sum_bool,jump_zero,jump_pole,hp,hz]
  have he (j : Fin m) :
      (if j < i then A j - D j else 0) + (if j ≤ i then D j - A (j-1) else 0) =
      (if j < i then A j else 0) - (if j ≤ i then A (j-1) else 0) +
        (if j = i then D i else 0) := by
    rcases lt_trichotomy j i with hj|rfl|hj
    · simp [hj,hj.le,hj.ne]
    · simp
      ring
    simp [hj.not_gt,hj.not_ge,hj.ne']
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,tail_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

include h in
theorem negative (i : Fin m) {x : ℝ} (hx : x ∈ Ioo (t (i,false)) (t (i,true))) :
    (schedule A D t b g ht hop).offset x = D i := by
  apply value
  · intro j
    exact ⟨fun hj => le_of_not_gt fun he => (h.next _ _ he).not_ge (hj.trans hx.2).le,
      fun hj => (h.poles.monotone hj).trans_lt hx.1⟩
  intro j
  exact ⟨fun hj => h.zeros.lt_iff_lt.mp (hj.trans hx.2),fun hj => (h.next _ _ hj).trans hx.1⟩

private theorem paired (x : ℝ) (i : Fin m)
    (hp : ∀ j, t (j,false) < x ↔ j < i)
    (hz : ∀ j, t (j,true) < x ↔ j < i) :
    (schedule A D t b g ht hop).offset x = A (i-1) := by
  unfold Schedule.offset Schedule.crossed
  rw [Fintype.sum_prod_type]
  simp only [schedule,Fintype.sum_bool,jump_zero,jump_pole,hp,hz]
  have he (j : Fin m) :
      (if j < i then A j - D j else 0) + (if j < i then D j - A (j-1) else 0) =
      (if j < i then A j else 0) - (if j ≤ i then A (j-1) else 0) +
        (if j = i then A (i-1) else 0) := by
    rcases lt_trichotomy j i with hj|rfl|hj
    · simp [hj,hj.le,hj.ne]
    · simp
    simp [hj.not_gt,hj.not_ge,hj.ne']
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,tail_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

include h in
theorem positive (i : Fin m) {x : ℝ} (hx : x ∈ Ioo (t (i-1,true)) (t (i,false))) :
    (schedule A D t b g ht hop).offset x = A (i-1) := by
  apply paired
  · intro j
    exact ⟨fun hj => h.poles.lt_iff_lt.mp (hj.trans hx.2),fun hj =>
      (h.pair j).trans ((h.zeros.monotone (le_prev hj)).trans_lt hx.1)⟩
  intro j
  exact ⟨fun hj => h.poles.lt_iff_lt.mp ((h.pair j).trans (hj.trans hx.2)),
    fun hj => (h.zeros.monotone (le_prev hj)).trans_lt hx.1⟩

include h in
theorem first {x : ℝ} (hx : x < t (0,false)) :
    (schedule A D t b g ht hop).offset x = A (0-1) := by
  apply paired
  · intro j
    simp [(hx.trans_le (h.poles.monotone (Fin.zero_le j))).not_gt]
  intro j
  simp [((hx.trans_le (h.poles.monotone (Fin.zero_le j))).trans (h.pair _)).not_gt]

include h in
theorem last {x : ℝ} (hx : t (0-1,true) < x) :
    (schedule A D t b g ht hop).offset x = A (0-1) := by
  have he (j : Endpoint m) : t j < x := by
    rcases j with ⟨j,_|_⟩
    · exact (h.pair _).trans ((h.zeros.monotone (last_index j)).trans_lt hx)
    exact (h.zeros.monotone (last_index j)).trans_lt hx
  simp [Schedule.offset,Schedule.crossed,schedule,he,balanced]

end Interlaces
end Stability.Isolation.Clock
