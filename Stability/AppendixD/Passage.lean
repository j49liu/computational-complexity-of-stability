import Stability.Section03.LSBounded

/-! # Counting passages in Appendix D

Truncate the cosine at ±19/20. This function of the lifted phase
cannot increase. Every turn outside the two contracting arcs consumes
a fixed amount of its range. The resulting bound applies to every
finite segment, even when a radial crossing ends between two sections.
-/

noncomputable section
namespace Stability.Isolation.Passage
open Real Set

def level (x : ℝ) := max (-19/20) (min (19/20) (cos x))
def Near (x : ℝ) := 9/10 ≤ |cos x|

structure Step (l x y : ℝ) : Prop where
  positive : 0 < l
  short : |y-x| ≤ 1/32
  error : |y-x-l*sin x| ≤ l/16

variable {l x y : ℝ}

theorem bounds (x : ℝ) : -1 ≤ level x ∧ level x ≤ 1 := by
  unfold level
  exact ⟨le_max_of_le_left (by norm_num),
    max_le (by norm_num) (min_le_of_left_le (by norm_num))⟩

theorem Step.local_drop (h : Step l x y) (hx : |cos x| ≤ 63/64) :
    cos y + l/256 ≤ cos x := by
  have hp := h.positive
  have hs : 1/8 ≤ |sin x| := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    nlinarith [Real.sin_sq_add_cos_sq x,sq_abs (sin x),abs_nonneg (sin x)]
  let f := fun t : ℝ => cos (x+t*(y-x))
  let g := fun t : ℝ => -sin (x+t*(y-x)) * (y-x)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    simpa [f,g] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x).cos
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (by unfold f; fun_prop) (fun t _ => hd t)
  simp [f,g] at he
  have ht' : |sin (x+t*(y-x)) - sin x| ≤ 1/32 := by
    apply (abs_sin_sub_sin_le _ _).trans
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans h.short
  obtain ⟨ha,hb⟩ := abs_le.mp ht'
  obtain ⟨hu,hv⟩ := abs_le.mp h.error
  rcases le_abs.mp hs with h₁ | h₁
  · have h₂ : l/16 ≤ y-x := by nlinarith
    have h₃ : 1/16 ≤ sin (x+t*(y-x)) := by linarith
    nlinarith [mul_le_mul h₃ h₂ (by positivity) (by linarith)]
  · have h₂ : l/16 ≤ -(y-x) := by nlinarith
    have h₃ : 1/16 ≤ -sin (x+t*(y-x)) := by linarith
    nlinarith [mul_le_mul h₃ h₂ (by positivity) (by linarith)]

theorem Step.mono (h : Step l x y) : level y ≤ level x := by
  have hc := abs_le.mp ((abs_cos_sub_cos_le y x).trans h.short)
  unfold level
  by_cases hx : |cos x| ≤ 63/64
  · exact max_le_max le_rfl (min_le_min le_rfl (by linarith [h.local_drop hx,h.positive]))
  rcases lt_abs.mp (lt_of_not_ge hx) with hp | hn
  · rw [min_eq_left (by linarith : 19/20 ≤ cos x)]
    exact max_le_max le_rfl (min_le_left _ _)
  exact max_le le_sup_left ((min_le_right _ _).trans (le_max_of_le_left (by linarith)))

theorem Step.drop (h : Step l x y) (hx : ¬ Near x) : level y + l/256 ≤ level x := by
  have ha := lt_of_not_ge hx
  have hc := abs_lt.mp ha
  have hd := abs_le.mp ((abs_cos_sub_cos_le y x).trans h.short)
  unfold level
  rw [min_eq_right (by linarith : cos x ≤ 19/20),min_eq_right (by linarith : cos y ≤ 19/20),
    max_eq_right (by linarith : -19/20 ≤ cos y),max_eq_right (by linarith : -19/20 ≤ cos x)]
  exact h.local_drop (ha.le.trans (by norm_num))

theorem Step.trap (h : Step l x y) (hx : cos x ≤ -9/10) : cos y ≤ -9/10 := by
  have hm := h.mono
  unfold level at hm
  have h' : min (19/20) (cos y) ≤ -9/10 :=
    (le_max_right _ _).trans (hm.trans (max_le (by norm_num) (min_le_of_right_le hx)))
  exact (min_le_iff.mp h').resolve_left (by norm_num)

end Stability.Isolation.Passage
