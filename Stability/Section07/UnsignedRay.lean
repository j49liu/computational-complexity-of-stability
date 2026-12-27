import Stability.Section07.UnsignedCuts
import Stability.Section07.NetworkData
import Stability.Section05.Calculus

/-! Exact alignment of the marker with its phase. This supplies
both directions of the ray test, including negative turn numbers. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Transport
open Complex
variable {r z : ℝ} {y q : ℝ → ℂ} {φ : ℝ → ℝ}

theorem ray_iff_int {x : ℂ} {c : ℝ} (hc : 0 < c)
    (he : x = (c:ℂ) * exp (((z/r : ℝ):ℂ)*I)) (hr : 0 < r) :
    Ray x ↔ ∃ j : ℤ, z = (j:ℝ) * (2*Real.pi*r) := by
  have hh : Ray x ↔ exp (((z/r : ℝ):ℂ)*I) = 1 := by
    constructor
    · intro hx
      have hn : ‖x‖ = c := by rw [he,norm_mul,norm_exp_ofReal_mul_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      have hm : x = (x.re:ℂ) := by apply Complex.ext <;> simp [hx.2]
      have hu : x.re = c := by
        nth_rw 1 [hm] at hn
        simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hn
      rw [hu] at hm
      exact mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')
        (he.symm.trans (hm.trans (mul_one _).symm))
    intro hh
    rw [he,hh,mul_one]
    exact ⟨hc,rfl⟩
  rw [hh,exp_eq_one_iff]
  apply exists_congr
  intro j
  constructor
  · intro hj
    have hi := congrArg Complex.im hj
    norm_num [Complex.mul_im,Complex.mul_re] at hi
    rw [show z = z/r*r from (div_mul_cancel₀ _ hr.ne').symm,hi]
    ring
  intro hj
  rw [hj,← mul_assoc,mul_div_cancel_right₀ _ hr.ne']
  push_cast
  ring

theorem ray_of_factor {x : ℂ} {s : ℂ} {u : ℝ}
    (hr : 0 < r) (h₀ : Starts x r z) (hu : u - r*s.im = z) :
    Ray (exp s * x) ↔ ∃ j : ℤ, u = (j:ℝ) * (2*Real.pi*r) := by
  refine ray_iff_int (c := ‖x‖*Real.exp s.re)
    (mul_pos (norm_pos_iff.mpr h₀.1) (Real.exp_pos _)) ?_ hr
  have hh : s + ((z/r:ℝ):ℂ)*I = (s.re:ℂ) + ((u/r:ℝ):ℂ)*I := by
    apply Complex.ext
    · simp
    simp
    field_simp
    linarith
  nth_rw 1 [h₀.2]
  rw [mul_left_comm,← exp_add,hh,exp_add,ofReal_mul,ofReal_exp,mul_assoc]

theorem ray_all (hr : 0 < r) (h₀ : Starts (y 0) r (φ 0)) (hc : ContinuousOn y (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt y (q t * y t) t)
    (hf : ContinuousOn φ (Ici 0)) (hp : ∀ t, 0 < t → HasDerivAt φ (r * (q t).im) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Ray (y t) ↔ ∃ j : ℤ, φ t = (j:ℝ) * (2*Real.pi*r) := by
  have ha : φ t - r * (time q t).im = φ 0 := by
    have hconst := same (f := fun s => φ s - r * (time q s).im)
      (hf.sub (continuousOn_const.mul (Complex.continuous_im.comp (cont hq)).continuousOn)) (fun s hs => by
        have h : HasDerivAt (fun s => (time q s).im) (q s).im s :=
          imCLM.hasFDerivAt.comp_hasDerivAt s (clock_at hq hs.le)
        simpa using (hp s hs).fun_sub (h.const_mul r)) ht
    simpa using hconst
  rw [complex hc hq hd ht]
  exact ray_of_factor hr h₀ ha

end Transport
end Stability.Radial.Lift
