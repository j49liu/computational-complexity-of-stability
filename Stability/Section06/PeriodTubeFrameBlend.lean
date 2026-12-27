import Stability.Section06.PeriodTubeFrameArc

/-! # Smooth interpolation of positively oriented transverse frames -/

noncomputable section

namespace Stability.Period.Routing.Chart.Frame
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

open Matrix

open Real (smoothTransition)

def vol (a x y : U) := (a ⨯₃ x) ⬝ᵥ y

theorem vol_eq_det (a x y : U) : vol a x y = Matrix.det ![a,x,y] := by
  rw [vol,dotProduct_comm,triple_product_permutation,triple_product_eq_det]

theorem vol_swap (a x y : U) : vol a x y = - vol a y x := by
  rw [vol,dotProduct_comm,triple_product_permutation,vol,dotProduct_comm (a ⨯₃ y),
    triple_product_permutation,← cross_anticomm y a,dotProduct_neg,neg_neg]

@[simp] theorem vol_same (a x : U) : vol a x x = 0 := by
  rw [vol,dotProduct_comm,dot_cross_self]

variable {a x y u v p : U}

theorem intermediate_exists (hx : 0 < vol a x y) (hu : 0 < vol a u v) :
    ∃ p : U, vol a x p ≠ 0 ∧ vol a p u ≠ 0 := by
  by_cases h₁ : vol a u y = 0
  · by_cases h₂ : vol a x v = 0
    · refine ⟨y+v,?_,?_⟩
      · rw [vol,dotProduct_add]
        change vol a x y + vol a x v ≠ 0
        rw [h₂,add_zero]
        exact hx.ne'
      · rw [vol_swap,vol,dotProduct_add]
        change -(vol a u y + vol a u v) ≠ 0
        rw [h₁,zero_add]
        exact neg_ne_zero.mpr hu.ne'
    exact ⟨v,h₂,by rw [vol_swap]; exact neg_ne_zero.mpr hu.ne'⟩
  exact ⟨y,hx.ne',by rw [vol_swap]; exact neg_ne_zero.mpr h₁⟩

def mix (r : ℝ) (x y : U) := (1-r) • x + r • y

@[simp] theorem mix_zero (x y : U) : mix 0 x y = x := by simp [mix]
@[simp] theorem mix_one (x y : U) : mix 1 x y = y := by simp [mix]

theorem mix_transverse (h : vol a x y ≠ 0) (r : ℝ) : a ⨯₃ mix r x y ≠ 0 := by
  intro he
  have hv : vol a (mix r x y) y = 0 := by rw [vol,he,zero_dotProduct]
  have h' : vol a (mix r x y) y = (1-r) * vol a x y + r * vol a y y := by
    simp only [mix,vol,map_add,map_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [h',vol_same,mul_zero,add_zero] at hv
  have hr := (mul_eq_zero.mp hv).resolve_right h
  rw [← sub_eq_zero.mp hr,mix_one] at he
  exact h (by rw [vol_swap,vol,he,zero_dotProduct,neg_zero])

theorem mix_positive (hy : 0 < vol a x y) (hv : 0 < vol a x v) (r : ℝ) :
    0 < vol a x (mix (smoothTransition r) y v) := by
  have h : vol a x (mix (smoothTransition r) y v) =
      (1-smoothTransition r) * vol a x y + smoothTransition r * vol a x v := by
    rw [vol,mix,dotProduct_add,dotProduct_smul,dotProduct_smul]
    rfl
  rw [h]
  have hlo := Real.smoothTransition.nonneg r
  have hhi := Real.smoothTransition.le_one r
  rcases hlo.eq_or_lt with hr | hr
  · simpa [← hr] using hy
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hhi) hy.le) (mul_pos hr hv)

theorem cross_positive (h : 0 < vol a x y) : 0 < vol a x (a ⨯₃ x) := by
  rw [vol_eq_det]
  apply frame_det_pos
  intro he
  exact h.ne' (by rw [vol,he,zero_dotProduct])


/-- Rotate the first vector through an intermediate direction that stays
transverse to both frames. -/
def first (r : ℝ) (p x u : U) :=
  mix (smoothTransition (r-1)) x (mix (smoothTransition (r-2)) p u)

/-- Before and after the rotation interpolate the second vector to and
from the cross product with the tangent. -/
def second (r : ℝ) (p a x y u v : U) :=
  mix (smoothTransition r) y
    (mix (smoothTransition (r-3)) (a ⨯₃ first r p x u) v)

theorem left {r : ℝ} (hr : r ≤ 0) (p a x y u v : U) :
    first r p x u = x ∧ second r p a x y u v = y := by
  simp [first,second,Real.smoothTransition.zero_of_nonpos hr,
    Real.smoothTransition.zero_of_nonpos (show r-1 ≤ 0 by linarith)]

theorem right {r : ℝ} (hr : 4 ≤ r) (p a x y u v : U) :
    first r p x u = u ∧ second r p a x y u v = v := by
  simp [first,second,Real.smoothTransition.one_of_one_le (show 1 ≤ r by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ r-1 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ r-2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ r-3 by linarith)]

theorem positive (hx : 0 < vol a x y) (hu : 0 < vol a u v)
    (hp : vol a x p ≠ 0) (hp' : vol a p u ≠ 0) (r : ℝ) :
    0 < vol a (first r p x u) (second r p a x y u v) := by
  unfold second
  rcases le_total r 1 with hr|hr
  · have he : first r p x u = x := by
      rw [first,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr),mix_zero]
    rw [he,Real.smoothTransition.zero_of_nonpos (show r-3 ≤ 0 by linarith),mix_zero]
    exact mix_positive hx (cross_positive hx) _
  rw [Real.smoothTransition.one_of_one_le hr,mix_one]
  rcases le_total 3 r with h₃|h₃
  · have he : first r p x u = u := by
      rw [first,Real.smoothTransition.one_of_one_le (show 1 ≤ r-1 by linarith),mix_one,
        Real.smoothTransition.one_of_one_le (show 1 ≤ r-2 by linarith),mix_one]
    rw [he]
    exact mix_positive (cross_positive hu) hu _
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₃),mix_zero,vol_eq_det]
  apply frame_det_pos
  rcases le_total r 2 with h₂|h₂
  · rw [first,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂),mix_zero]
    exact mix_transverse hp _
  · rw [first,Real.smoothTransition.one_of_one_le (show 1 ≤ r-1 by linarith),mix_one]
    exact mix_transverse hp' _


section Smooth
variable {s : ℝ} {R : ℝ → ℝ} {A X Y V W : ℝ → U}

theorem smooth_mix (hr : ContDiffAt ℝ ∞ R s)
    (hx : ContDiffAt ℝ ∞ X s) (hy : ContDiffAt ℝ ∞ Y s) :
    ContDiffAt ℝ ∞ (fun t => mix (smoothTransition (R t)) (X t) (Y t)) s := by
  have h : ContDiffAt ℝ ∞ (fun t => smoothTransition (R t)) s :=
    Real.smoothTransition.contDiffAt.comp s hr
  exact (((contDiffAt_const (c := (1:ℝ))).sub h).fun_smul hx).add (h.fun_smul hy)

theorem smooth (p : U) (hr : ContDiffAt ℝ ∞ R s)
    (ha : ContDiffAt ℝ ∞ A s) (hx : ContDiffAt ℝ ∞ X s) (hy : ContDiffAt ℝ ∞ Y s)
    (hu : ContDiffAt ℝ ∞ V s) (hv : ContDiffAt ℝ ∞ W s) :
    ContDiffAt ℝ ∞ (fun t => first (R t) p (X t) (V t)) s ∧
    ContDiffAt ℝ ∞ (fun t => second (R t) p (A t) (X t) (Y t) (V t) (W t)) s := by
  have h : ContDiffAt ℝ ∞ (fun t => first (R t) p (X t) (V t)) s :=
    smooth_mix (hr.sub (contDiffAt_const (c := 1))) hx
      (smooth_mix (hr.sub (contDiffAt_const (c := 2))) (contDiffAt_const (c := p)) hu)
  exact ⟨h,smooth_mix hr hy
    (smooth_mix (hr.sub (contDiffAt_const (c := 3))) (smooth_cross ha h) hv)⟩

theorem smooth_vol (ha : ContDiffAt ℝ ∞ A s) (hx : ContDiffAt ℝ ∞ X s)
    (hy : ContDiffAt ℝ ∞ Y s) :
    ContDiffAt ℝ ∞ (fun t => vol (A t) (X t) (Y t)) s := by
  have hu := contDiffAt_pi.mp (smooth_cross ha hx)
  have hv := contDiffAt_pi.mp hy
  simp_rw [vol,dotProduct,Fin.sum_univ_three]
  exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))

end Smooth
end Stability.Period.Routing.Chart.Frame

