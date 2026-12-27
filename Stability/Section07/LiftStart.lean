import Stability.Section07.PatchSphere

/-! The angular clock has a positive factor on both open hemispheres.
One may choose a physical start on any ray at a prescribed test radius. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Real

theorem radius_smul (c : ℝ) (x : E) : radius (c • x) = |c| * radius x := by
  have ha : 0 ≤ radius (c • x) := sqrt_nonneg _
  have hb : 0 ≤ radius x := sqrt_nonneg _
  apply (sq_eq_sq₀ ha (by positivity)).mp
  simp only [mul_pow,sq_abs,radius_sq,coord,map_smul,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]

theorem section_pos (u : U) : 0 < radius (embed u) :=
  radius_pos (fun he => by have h := embed_w u; simp [he,vertical,coord] at h)

theorem sample (v : U) {s : ℝ} (hs : 0 < s) :
    ∃ x, vertical x ≠ 0 ∧ point x = v ∧ radius x^2 = s := by
  let c := sqrt s / radius (embed v)
  have hr := section_pos v
  have hc : 0 < c := by unfold c; positivity
  have hv : vertical (c • embed v) = c := by
    change (sep 2).symm (c • embed v) w = c
    rw [map_smul,Pi.smul_apply,smul_eq_mul,show (sep 2).symm (embed v) w = 1 from embed_w _,
      mul_one]
  refine ⟨c • embed v,by rw [hv]; exact hc.ne',?_,?_⟩
  · funext i
    rw [point,hv,coord,map_smul,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hc.ne']
    simp [embed]
  rw [radius_smul,abs_of_pos hc,show c * radius (embed v) = sqrt s from
    div_mul_cancel₀ _ hr.ne',sq_sqrt hs.le]

def delay (l : ℕ) (v : U) := ((radius (embed v))⁻¹)^(2*l)

theorem delay_pos (l : ℕ) (v : U) : 0 < delay l v :=
  pow_pos (inv_pos.mpr (section_pos v)) _

theorem delay_eq (l : ℕ) {x : E} (hx : vertical x ≠ 0) :
    delay l (point x) = (vertical x / radius x)^(2*l) := by
  have h : vertical x • embed (point x) = x := by
    apply (sep 2).symm.injective
    rw [map_smul,embed,LinearIsometryEquiv.symm_apply_apply]
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Pi.smul_apply,Fin.snoc_last,smul_eq_mul,mul_one]; rfl
    | cast i =>
      simp only [Pi.smul_apply,Fin.snoc_castSucc,smul_eq_mul,point]
      exact mul_div_cancel₀ _ hx
  have hr : |vertical x| * radius (embed (point x)) = radius x := by
    rw [← radius_smul,h]
  rw [delay,← hr,← (even_two.mul_right l).pow_abs (vertical x / _)]
  congr 1
  rw [abs_div,abs_of_nonneg (mul_nonneg (abs_nonneg _) (section_pos _).le),
    div_mul_eq_div_div,div_self (abs_ne_zero.mpr hx),one_div]

end Stability.Radial.Lift
