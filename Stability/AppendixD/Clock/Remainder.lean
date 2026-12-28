import Stability.AppendixD.Clock.Primitive

/-! # Uniform phase error away from the endpoints

With a collar of radius r around each endpoint the unrounded phase
has a pole of size at most π/r. Pulse widths of order r² make the
phase error of order r outside the collars. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real Set

private theorem atan_pos_error (x : ℝ) (hx : 0 ≤ x) : |arctan x - x| ≤ |x|^3/3 := by
  let f (z : ℝ) := arctan z - z + z^3/3
  have hd (z : ℝ) : HasDerivAt f (z^4/(1+z^2)) z := by
    apply (((hasDerivAt_arctan z).sub (hasDerivAt_id' z)).add
      (((hasDerivAt_id' z).pow 3).div_const 3)).congr_deriv
    norm_num
    field_simp
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd (fun z => by positivity)
  have h := hm hx
  simp only [f,arctan_zero,sub_zero,zero_pow (by decide : (3:ℕ) ≠ 0),zero_div,add_zero] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (arctan_le_self hx)),abs_of_nonneg hx]
  linarith

theorem atan_error (x : ℝ) : |arctan x - x| ≤ |x|^3/3 := by
  rcases le_total 0 x with h|h
  · exact atan_pos_error x h
  simpa only [arctan_neg,neg_sub_neg,abs_sub_comm x,abs_neg] using atan_pos_error (-x) (neg_nonneg.mpr h)

theorem cot_bound {r t : ℝ} (hr : 0 < r) (hl : r ≤ |t|) (hu : |t| ≤ 2*π-r) :
    |cotHalf t| ≤ π / r := by
  have hs : r / π ≤ sin (|t| / 2) := by
    rcases le_total |t| π with h|h
    · apply le_trans _ (mul_le_sin (by positivity) (by linarith))
      field_simp
      linarith
    rw [← sin_pi_sub (|t|/2)]
    apply le_trans _ (mul_le_sin (by linarith) (by linarith))
    field_simp
    linarith
  have h : r/π ≤ |sin (t/2)| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at hs
      exact hs.trans (le_abs_self _)
    rw [abs_of_nonpos h,neg_div,sin_neg] at hs
    exact hs.trans (neg_le_abs _)
  rw [cotHalf,abs_div,div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) hr]
  exact (mul_le_of_le_one_left hr.le (abs_cos_le_one _)).trans
    ((div_le_iff₀' pi_pos).mp h)

private theorem scaled_error {b u r z : ℝ} (hu : 0 < u) (hr : 0 < r)
    (he : u ≤ |b| *r^2) (hz : |z| ≤ π/r) :
    |b/u * arctan (u*z) - b*z| ≤ π^3 / 3 * |b|^3 * r := by
  calc
    _ = |b/u| * |arctan (u*z) - u*z| := by
      rw [← abs_mul,mul_sub,← mul_assoc,div_mul_cancel₀ _ hu.ne']
    _ ≤ |b/u| * (|u*z|^3/3) :=
      mul_le_mul_of_nonneg_left (atan_error _) (abs_nonneg _)
    _ = |b| * u^2 * |z|^3 / 3 := by
      rw [abs_mul,abs_div,abs_of_pos hu]
      field_simp
    _ ≤ |b| * (|b| *r^2)^2 * (π/r)^3 / 3 := by gcongr
    _ = _ := by field_simp

namespace Schedule
variable {ι : Type} [Fintype ι] (S : Schedule ι)

def phase (t : ℝ) := S.constant + ∑ i, S.residue i * cotHalf (t-S.endpoint i)

def ideal (t : ℝ) := S.phase t + 2*π*S.offset t

def error := π^3 / 3 * ∑ i, |S.residue i|^3

theorem error_nonneg : 0 ≤ S.error := by
  unfold error
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)

structure Collar (r : ℝ) : Prop where
  pos : 0 < r
  left : ∀ i, r ≤ S.endpoint i
  right : ∀ i, S.endpoint i ≤ 2*π-r
  narrow : ∀ i, S.width i ≤ |S.residue i| * r^2

theorem phase_error {r t : ℝ} (h : S.Collar r) (ht : t ∈ Icc 0 (2*π))
    (hfar : ∀ i, r ≤ |t-S.endpoint i|) : |S.primitive t - S.ideal t| ≤ S.error * r := by
  have hn (i) : t ≠ S.endpoint i := sub_ne_zero.mp (abs_pos.mp (h.pos.trans_le (hfar i)))
  have hc (i) : |cotHalf (t-S.endpoint i)| ≤ π/r := by
    apply cot_bound h.pos (hfar i)
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,h.left i,h.right i]
  have he : S.primitive t - S.ideal t =
      ∑ i, (S.rounded i t - S.residue i * cotHalf (t-S.endpoint i)) := by
    rw [S.arc_formula ht hn,ideal,phase,Finset.sum_sub_distrib]
    ring
  rw [he,error,Finset.mul_sum,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun i _ => scaled_error (S.width_pos i) h.pos (h.narrow i) (hc i)

end Schedule
end Stability.Isolation.Clock
