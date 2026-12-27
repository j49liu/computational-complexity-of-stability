import Stability.Section09.Cap

/-! # Projecting away from the equator and the exceptional pole -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

def affine (Y : Cap ι) := (Y none)⁻¹ • body Y

def primitive (U : Cap ι) := (1 + U none)⁻¹ • body U

variable [Fintype ι] {Y U : ℝ → Cap ι} {t : ℝ}

theorem project_base {P : Vec ι} (h : HasDerivAt Y (baseRate (Y t) P) t)
    (hw : Y t none ≠ 0) : HasDerivAt (affine ∘ Y) P t := by
  have hw' := hasDerivAt_pi.mp h none
  apply ((hw'.inv hw).smul (body_deriv h)).congr_deriv
  simp only [Pi.inv_apply,baseRate,body_cap,top_cap,Function.comp_apply,smul_smul]
  rw [inv_mul_cancel₀ hw,one_smul,sub_add_eq_add_sub]
  field_simp
  module

theorem project_acc {g : Vec ι} (h : HasDerivAt U (accRate (U t) g) t)
    (hd : 1 + U t none ≠ 0) : HasDerivAt (primitive ∘ U) g t := by
  have hd' := (hasDerivAt_pi.mp h none).const_add 1
  apply ((hd'.inv hd).smul (body_deriv h)).congr_deriv
  simp only [Pi.inv_apply,accRate,body_cap,top_cap,Function.comp_apply,smul_sub,smul_smul]
  rw [inv_mul_cancel₀ hd,one_smul]
  field_simp
  module

omit [Fintype ι] in
theorem projection_cont (h : Continuous Y) (hw : ∀ t, Y t none ≠ 0) :
    Continuous (affine ∘ Y) :=
  (((continuous_apply none).comp h).inv₀ hw).smul (body_continuous.comp h)

omit [Fintype ι] in
theorem affine_at {y : Cap ι} (hw : y none ≠ 0) : ContinuousAt affine y :=
  ((continuous_apply none).continuousAt.inv₀ hw).smul body_continuous.continuousAt

omit [Fintype ι] in
theorem primitive_at {u : Cap ι} (hu : 1 + u none ≠ 0) : ContinuousAt primitive u :=
  ((continuous_const.add (continuous_apply none)).continuousAt.inv₀ hu).smul
    body_continuous.continuousAt

theorem size_affine {y : Cap ι} (hy : size y = 1) (hw : y none ≠ 0) :
    (y none)^2 * size (affine y) ≤ 1 := by
  rw [affine,size_smul,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hw),one_mul]
  rw [size_cap] at hy
  nlinarith

end Stability.Reward
